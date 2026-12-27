#!/usr/bin/env python3
"""Check Ring.v1 admission, proof repair, and recorded search decisions.

Use --quick to run without timing evidence. All mutations are temporary.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import re
import shutil
import tempfile
from unittest.mock import patch

from audit import (ROOT, check_lock, code_key, decision, digest, get, lock_inputs,
                   proof_key, submission, validate_pair)
from bench import measure
import frontend
import generator as gen
import m5
from review import frozen_pair
import validator as v

count=0


def verify(test,msg):
    global count
    if not test:
        raise RuntimeError(msg)
    count+=1
    print("PASS",msg,flush=True)


def rejected(label,fn,stage,part=""):
    try:
        fn()
    except (v.Failed,ValueError,m5.Limit) as e:
        if getattr(e,"stage",type(e).__name__)!=stage or part not in str(e):
            raise
        verify(True,label)
    else:
        raise RuntimeError(label+" was accepted")


def admission(temp,base,policy):
    candidate=temp/"submission"
    candidate.mkdir()
    source=candidate/"ring.c"
    source.write_bytes(base)
    verify(submission(candidate)==base,"single regular C submission")
    for f in ("policy.json","authority.json","challenge.lean.in","weights.json",
              "ring.h","Core.olean","generator.py","frontend.py"):
        injected=candidate/f
        injected.write_text("{}")
        rejected("C19 extra "+f,lambda:submission(candidate),"authority","only a single")
        injected.unlink()
    source.unlink()
    source.symlink_to(ROOT/"baseline/ring.c")
    rejected("C19 symlink",lambda:submission(candidate),"authority","only a single")
    source.unlink()
    original=temp/"other.c"
    original.write_bytes(base)
    source.hardlink_to(original)
    rejected("C19 hard link",lambda:submission(candidate),"authority","only a single")
    for kind in ("variants","proof_attempts","repairs"):
        budget=m5.Budget(policy["search"])
        for _ in range(budget.limits["max_"+kind]):
            budget.take(kind)
        rejected("hard limit for "+kind,lambda:budget.take(kind),"Limit","limit")
    budget=m5.Budget(policy["search"])
    budget.start-=budget.limits["max_seconds"]
    rejected("elapsed window",lambda:budget.take("variants"),"Limit","window")


def forged_ids(temp,raw):
    # Preserve exactly the same source, declaration names and operand types.
    # Only the target IDs in this copy of Clang's dump change.
    ast=v.dump_ast(temp,raw)
    expected=deepcopy(ast)
    nodes=list(frontend.walk(ast))
    append=next(n for n in reversed(nodes)
                if n.get("kind")=="FunctionDecl" and n["name"]=="ring_append")
    refs=[n["referencedDecl"] for n in frontend.walk(append) if n.get("kind")=="DeclRefExpr"]
    local=next(n for n in refs if n["name"]=="offset")
    other=next(n for n in refs if n["name"]=="n")
    field=next(n for n in nodes if n.get("kind")=="MemberExpr" and n["name"]=="head")
    cap=next(n for n in nodes if n.get("kind")=="FieldDecl" and n["name"]=="cap")
    call=next(n for n in refs if n["name"]=="ring_reserve")
    reserve=next(n for n in nodes if n.get("name")=="ring_reserve" and "previousDecl" in n)
    with_alias=next(n["type"] for n in nodes if n.get("type",{}).get("qualType")=="size_t"
                    and "typeAliasDeclId" in n["type"])
    for label,obj,key,target in [
            ("same-typed parameter",local,"id",other["id"]),
            ("same-typed field",field,"referencedMemberDecl",cap["id"]),
            ("callee",call,"id",reserve["previousDecl"]),
            ("prior prototype",append,"previousDecl",reserve["previousDecl"]),
            ("type alias",with_alias,"typeAliasDeclId","0xdeadbeef")]:
        with patch.dict(obj,{key:target}):
            rejected("forged "+label+" identity",
                     lambda:frontend.extract(raw,ast,lambda _:expected),"Rejected","typed AST")


def extraction(temp,base,policy):
    v.prepare(temp)
    params=v.extract(temp,base)
    verify(digest(params)==digest(dict(mask=False, split=False, cutoff=0, release=True)),
           "scalar remainder incumbent")
    for mask,split,k in gen.space(policy["search"]):
        raw=gen.generate(mask,split,k)
        got=v.extract(temp,raw)
        if digest(got)!=digest(dict(mask=mask,split=split,cutoff=k,release=True)):
            raise RuntimeError(f"incorrect extraction for {mask,split,k}")
    verify(True,"all configured wrap and split strategies")
    good=gen.generate(True,True,128)
    terms=v.extract(temp,good)
    renamed=re.sub(rb"\b(r|src|dst|p|first|i|offset|n)\b",rb"renamed_\1",good)
    renamed=renamed.replace(b"    ",b"\t")
    verify(v.extract(temp,renamed)==terms and (temp/"src/ring.c").read_bytes()==renamed,
           "renamed locals and parameters, unchanged submission after reference comparison")
    for raw,cases in [
        (base,[
            ("wrong marker",b"Ring.write_v1",b"Ring.read_v1"),
            ("extra directive",b"r->data = NULL;",b"\n#define BAD 1\nr->data = NULL;"),
            ("hidden parameter bound",b"uint32_t *dst",b"uint32_t dst[(ring_init(r),1)]"),
            ("extra code",b"ring_init(r);",b"ring_init(r); ring_init(r);"),
            ("wrong growth",b"cap *= 2",b"cap *= 3"),
            ("wrong cap guard",b"need > RING_LIMIT",b"need >= RING_LIMIT"),
            ("wrong OOM result",b"if (p == NULL)\n        return false;",
                                b"if (p == NULL)\n        return true;"),
            ("copy past initialized prefix",b"i < r->len",b"i < r->cap"),
            ("bad stride",b"++i",b"i += 2"),
            ("missing destroy release",gen.FREE.encode(),b""),
            ("bad read advance",b"r->head + n",b"r->head + n + 1"),
            ("append bounds",b"n > r->len - offset",b"n > r->len + offset"),
            ("append stale offset",b"r->head + offset + i",b"r->head + n + i"),
            ("append overwrites source",b"r->head + r->len + i",b"r->head + offset + i")]),
        (good,[
            ("wrong mask",b"& (r->cap - 1)",b"& (r->cap - 2)"),
            ("mixed wrap strategy",b"& (r->cap - 1)",b"% r->cap"),
            ("wrong branch",b"r->len >= 128",b"r->len <= 128"),
            ("inconsistent cutoff",b"n >= 128",b"n >= 129"),
            ("wrong split",b"r->cap - tail",b"r->cap - r->head"),
            ("first copy extent",b"first * sizeof",b"r->cap * sizeof"),
            ("second copy extent",b"(n - first) * sizeof",b"n * sizeof"),
            ("wrong write source",b"r->data + tail, src,",b"r->data + tail, r->data,"),
            ("second source offset",b"src + first",b"src + n"),
            ("second destination offset",b"dst + first",b"dst + n")])]:
        for label,old,new in cases:
            if old not in raw:
                raise RuntimeError("stale mutation "+label)
            mutant=raw.replace(old,new,1)
            rejected(label,lambda:v.extract(temp,mutant),"unsupported")
    for k in (b"0",b"65537"):
        rejected("invalid cutoff "+k.decode(),lambda:v.extract(temp,good.replace(b">= 128",b">= "+k)),
                 "unsupported","cutoff")
    forged_ids(temp,good)
    return params,good,terms


def proofs(temp,base,params,good,terms):
    frozen=check_lock()
    for item in ("policy.json","bench/measure.py","src/ring.h","lean/History.lean",
                 "challenge.lean.in","baseline/ring.c","generator.py","frontend.py"):
        changed=lock_inputs()
        changed["files"][item]="0"*64
        with patch("audit.lock_inputs",return_value=changed):
            rejected("stale lock for "+item,check_lock,"authority","stale")
    tools=v.versions()
    module=temp/"module"
    module.mkdir()
    v.compile_core(module)
    old=v.challenge(params,terms,v.WEAK)
    new=v.challenge(params,terms,v.STRONG)
    rejected("C20 insufficient capacity invariant",lambda:v.prove(temp,old,module),"proof","omega")
    audit=v.prove(temp,new,module)
    verify(tuple(audit)==v.THEOREMS and old.replace(v.WEAK,v.STRONG)==new,
           "C20 repair changes only the invariant and passes all axiom audits")
    verify(proof_key(frozen,tools,good,old)!=proof_key(frozen,tools,good,new),
           "C20 rebind proof after repair")
    verify(code_key(good,tools)!=code_key(gen.generate(True,True,64),tools),
           "cutoff change invalidates build identity")
    verify(proof_key(frozen,tools,base,new)!=proof_key(frozen,tools,good,new),
           "C change invalidates proof identity")
    mutant=v.extract(temp,gen.generate(*gen.BASE,release=False))
    verify(digest(mutant)==digest({**params,"release":False}),"missing growth release reaches Lean")
    bad=v.challenge(params,mutant,v.STRONG)
    rejected("Lean rejects missing growth release",lambda:v.prove(temp,bad,module),
             "proof","candidate.release")
    header="theorem candidate_api : API candidate := by\n  apply certify <;> first | decide | exact copy_invariant"
    if new.count(header)!=1:
        raise RuntimeError("stale proof mutation")
    rejected("admitted proof",lambda:v.prove(temp,new.replace(header,
        "theorem candidate_api : API candidate := by sorry"),module),"proof","sorry")
    rejected("extra axiom",lambda:v.prove(temp,new.replace(header,
        "axiom illicit : API candidate\ntheorem candidate_api : API candidate := illicit"),module),
        "audit","unexpected axiom")


def reseal_record(r):
    r["sha256"]=measure._seal({k:t for k,t in r.items() if k!="sha256"})
    return r


def searches():
    seeds=set()
    for run in ("01","02","03"):
        ev=ROOT/"evidence"/run
        first=get(ev/"v1/record.json")
        a,b=first["attempts"]
        verify(a["status"]=="open" and b["status"]=="checked" and
               a["object"]==first["build"]["object"] and a["code_key"]==b["code_key"] and
               a["binding"]!=b["binding"],"C20 unchanged object, fresh proof in search "+run)
        negative=get(ev/"negative/record.json")
        verify(negative["status"]=="rejected" and negative["term"]["release"] is False,
               "missing release rejected in search "+run)
        policy,left,right,freeze=frozen_pair(ev)
        hold=get(ev/"holdout.json")
        seeds.add(hold["seed"])
        result=get(ev/"result.json")
        analysis=validate_pair(hold["raw"],left["build"],right["build"],policy,hold["seed"],True)
        verify(digest(freeze)==hold["freeze"]==result["freeze"] and
               digest(hold)==result["holdout"] and digest(analysis)==digest(result["analysis"]) and
               decision(analysis,right["build"]["text_bytes"],policy)==result["decision"],
               "replayed screens, holdout and decision for search "+run)
        receipts=get(ev/"receipts.json")
        files={p.relative_to(ev).as_posix() for p in ev.rglob("*") if p.is_file()}
        verify(files==set(receipts)|{"receipts.json"} and
               all(v.fingerprint(ev/name)==sha for name,sha in receipts.items()),
               "receipts for search "+run)
    verify(len(seeds)==3,"distinct held-out seeds")


def timing(temp):
    ev=temp/"records"
    shutil.copytree(ROOT/"evidence/01",ev)
    policy,left,right,frozen=frozen_pair(ev)
    item=get(ev/"holdout.json")
    seed=item["seed"]
    raw=item["raw"]
    check=lambda r:validate_pair(r,left["build"],right["build"],policy,seed,True)
    wrong=deepcopy(raw)
    wrong["binary_sha256"]["right"]="0"*64
    rejected("wrong timing binary",lambda:check(reseal_record(wrong)),"binding","executables")
    for key,change in [("payload",-1),("operations",0),("rounds",0),("first","unknown"),("left_ns",0)]:
        changed=deepcopy(raw)
        changed["rows"][-1][key]=change
        rejected("altered "+key,lambda:check(reseal_record(changed)),"ValueError")
    changed=deepcopy(raw)
    changed["rows"].pop()
    rejected("dropped observation",lambda:check(reseal_record(changed)),"ValueError","row")
    changed=deepcopy(raw)
    changed["calibration"][0][0]="unknown"
    rejected("altered calibration arm",lambda:check(reseal_record(changed)),"ValueError","calibration")
    changed=deepcopy(raw)
    changed["rounds"]["tiny_wrap"]+=1
    rejected("altered batch size",lambda:check(reseal_record(changed)),"ValueError","batch size")
    rejected("reused screening schedule",lambda:measure.analyze(raw,policy["weights"],False,seed),
             "ValueError","schedule")
    fpath=ev/"freeze.json"
    fpath.chmod(0o600)
    frozen["finalist"]=99
    fpath.write_bytes(v.encode(frozen))
    rejected("substituted finalist",lambda:frozen_pair(ev),"binding","freeze")
    # Keep artificial durations within the validator's bounds even on a fast CPU.
    changed=deepcopy(raw)
    tick=min(2500,(10**10-1)//(3*max(r["operations"] for r in changed["rows"])))
    for row in changed["rows"]:
        row["left_ns"]=row["operations"]*tick*2
        row["right_ns"]=row["operations"]*tick*(3 if row["case"]=="grow_4096" else 1)
    a=check(reseal_record(changed))
    verify(a["lower"]>1.02 and a["worst_upper"]>1.49 and
           "worst slowdown upper bound" in decision(a,700,policy)["reasons"],
           "aggregate win blocked by 50% critical regression")
    obj=deepcopy(a)
    obj.update(lower=1.10,worst_upper=1.01)
    obj["diagnostics"].update(half_drift=0,order_drift=0,lag1_abs=0,batches_under_10ms=0)
    verify(decision(obj,700,policy)["status"]=="local_pass","clean threshold control")
    limit=policy["promotion"]["max_text_bytes"]
    verify(decision(obj,limit+1,policy)["status"]=="retain","code size budget")
    obj["lower"]=policy["promotion"]["lower_must_exceed"]
    verify(decision(obj,700,policy)["status"]=="retain","strict lower bound")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick",action="store_true",help="omit checks that read timing evidence")
    options=parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        temp=Path(d)
        policy=json.loads((ROOT/"policy.json").read_bytes())
        base=(ROOT/"baseline/ring.c").read_bytes()
        admission(temp,base,policy)
        proofs(temp,base,*extraction(temp,base,policy))
        if not options.quick:
            searches()
            timing(temp)
    print(count,"checks passed")
