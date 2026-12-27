#!/usr/bin/env python3
"""Exercise policy, admission, proof repair and adversarial replay cases.

Run against a copy of evidence, with separately generated scratch sources.
"""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import tempfile
from unittest.mock import patch

from audit import (ROOT, check_lock, choose, code_key, decision, digest, get, lock_inputs,
                   proof_key, submission, validate_pair)
from bench import measure
import generator as gen
import m4
from pilot import measure as pilot
from review import frozen_pair
import validator as v

count=0


def passed(msg):
    global count
    count+=1
    print("PASS",msg,flush=True)


def verify(test,msg):
    if not test:
        raise RuntimeError(msg)
    passed(msg)


def rejected(label,fn,stage,part):
    try:
        fn()
    except (v.Failed,ValueError,m4.Limit) as e:
        if getattr(e,"stage",type(e).__name__)!=stage or part not in str(e):
            raise
        passed(label)
    else:
        raise RuntimeError(label+" was accepted")


def reseal_record(r):
    r["sha256"]=measure._seal({k:t for k,t in r.items() if k!="sha256"})
    return r


def main(temp):
    policy=json.loads((ROOT/"policy.json").read_bytes())
    base=(ROOT/"baseline/vec.c").read_bytes()
    frozen=check_lock()
    candidate=temp/"submission"
    candidate.mkdir()
    (candidate/"vec.c").write_bytes(base)
    verify(submission(candidate)==base,"single regular C submission")
    for f in ("policy.json","authority.json","challenge.lean.in","weights.json","vec.h","Core.olean"):
        injected=candidate/f
        injected.write_text("{}")
        rejected("C19 extra "+f,lambda:submission(candidate),"authority","only a single")
        injected.unlink()
    (candidate/"vec.c").unlink()
    (candidate/"vec.c").symlink_to(ROOT/"baseline/vec.c")
    rejected("C19 linked source",lambda:submission(candidate),"authority","only a single")
    for item in ("policy.json","bench/measure.py","src/vec.h","lean/History.lean","challenge.lean.in"):
        changed=lock_inputs()
        changed["files"][item]="0"*64
        with patch("audit.lock_inputs",return_value=changed):
            rejected("stale lock for "+item,check_lock,"authority","stale")
    for kind in ("variants","proof_attempts","repairs"):
        budget=m4.Budget(policy["search"])
        for _ in range(budget.limits["max_"+kind]):
            budget.take(kind)
        rejected("hard limit for "+kind,lambda:budget.take(kind),"Limit","limit")
    budget=m4.Budget(policy["search"])
    budget.start-=budget.limits["max_seconds"]
    rejected("elapsed window",lambda:budget.take("variants"),"Limit","window")
    v.prepare(temp)
    params=v.extract(temp,base)
    tools=v.versions()
    good=gen.generate(base,(128,True,True))
    terms=v.extract(temp,good)
    verify(terms=={**params,"cutoff":128},"hybrid cutoff and hints")
    for label,old,new in [
        ("wrong copy extent",b"v->len * sizeof",b"v->cap * sizeof"),
        ("altered predicate",b"v->len >= 128",b"v->len <= 128"),
        ("unapproved compiler attribute",b"noinline",b"always_inline"),
        ("push hint changes behavior",b"v->len == v->cap",b"v->len != v->cap"),
        ("missing empty guard",b"v->len != 0",b"v->len == 0"),
        ("extra code",b"vec_init(v);",b"vec_init(v); vec_init(v);")]:
        rejected(label,lambda:v.extract(temp,good.replace(old,new)),"unsupported","")
    module=temp/"module"
    module.mkdir()
    v.compile_core(module)
    old=v.challenge(params,terms,v.WEAK)
    new=v.challenge(params,terms,v.STRONG)
    rejected("C20 insufficient capacity invariant",lambda:v.prove(temp,old,module),"proof","omega")
    audit=v.prove(temp,new,module)
    verify(set(audit)==set(v.THEOREMS) and old.replace(v.WEAK,v.STRONG)==new,
           "C20 repair changes only the invariant and passes all axiom audits")
    verify(proof_key(frozen,tools,good,old)!=proof_key(frozen,tools,good,new),
           "C20 rebind proof after repair")
    verify(code_key(base,tools)!=code_key(gen.generate(base,(gen.LOOP,True,False)),tools),
           "compiler hint invalidates build identity")
    verify(proof_key(frozen,tools,base,new)!=proof_key(frozen,tools,good,new),
           "C change invalidates proof identity")
    for label,x,y,goal in [
            ("growth policy",b"v->cap * 2",b"v->cap * 3","factor"),
            ("copy tail",b"i < v->len",b"i < v->cap","tail"),
            ("bad stride",b"i++;",b"i += 2;","copyStep")]:
        mutant=v.extract(temp,good.replace(x,y,1))
        rejected("Lean rejects "+label,lambda:v.prove(temp,v.challenge(params,mutant,v.STRONG),module),
                 "proof",goal)
    header="theorem candidate_api : API candidate := by\n  apply certify <;> first | decide | exact copy_invariant"
    rejected("admitted proof",lambda:v.prove(temp,new.replace(header,
        "theorem candidate_api : API candidate := by sorry"),module),"proof","sorry")
    rejected("extra axiom",lambda:v.prove(temp,new.replace(header,
        "axiom illicit : API candidate\ntheorem candidate_api : API candidate := illicit"),module),
        "audit","unexpected axiom")

    seeds=set()
    for run in ("01","02","03"):
        ev=ROOT/"evidence"/run
        first=get(ev/"v1/record.json")
        verify(first["attempts"][0]["object"]==first["build"]["object"] and
               first["attempts"][0]["code_key"]==first["attempts"][1]["code_key"] and
               first["attempts"][0]["binding"]!=first["attempts"][1]["binding"],
               "C20 unchanged object, fresh proof in search "+run)
        hold=get(ev/"holdout.json")
        seeds.add(hold["seed"])
        receipts=get(ev/"receipts.json")
        verify(all(v.fingerprint(ev/name)==sha for name,sha in receipts.items()),
               "receipts for search "+run)
    verify(len(seeds)==3,"distinct held-out seeds")
    ev=temp/"records"
    shutil.copytree(ROOT/"evidence/01",ev)
    _,left,right,frozen=frozen_pair(ev)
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
        rejected("altered "+key,lambda:check(reseal_record(changed)),"ValueError","")
    changed=deepcopy(raw)
    changed["rows"].pop()
    rejected("dropped observation",lambda:check(reseal_record(changed)),"ValueError","row")
    rejected("reused screening schedule",lambda:measure.analyze(raw,policy["weights"],False,seed),
             "ValueError","schedule")
    fpath=ev/"freeze.json"
    fpath.chmod(0o600)
    frozen["finalist"]=99
    fpath.write_bytes(v.encode(frozen))
    rejected("substituted finalist",lambda:frozen_pair(ev),"binding","freeze")
    # Test the actual bootstrap statistic on a synthetic, matched record.
    changed=deepcopy(raw)
    for row in changed["rows"]:
        row["left_ns"]=row["operations"]*5000
        row["right_ns"]=row["operations"]*(7500 if row["case"]=="grow_65536" else 2500)
    a=check(reseal_record(changed))
    verify(a["lower"]>1.02 and a["worst_upper"]>1.49 and
           "worst slowdown upper bound" in decision(a,700,policy)["reasons"],
           "aggregate win blocked by 50% critical regression")
    obj=deepcopy(a)
    obj.update(lower=1.10,worst_upper=1.01)
    obj["diagnostics"].update(half_drift=0,order_drift=0,lag1_abs=0,batches_under_10ms=0)
    verify(decision(obj,700,policy)["status"]=="local_pass","clean threshold control")
    verify(decision(obj,1537,policy)["status"]=="retain","code size budget")
    obj["lower"]=1.02
    verify(decision(obj,700,policy)["status"]=="retain","strict lower bound")
    earlier=get(ROOT/"pilot/holdout.json")
    a=pilot.analyze(earlier["raw"],policy["weights"],True,earlier["seed"])
    result=get(ROOT/"pilot/result.json")
    verify(a==result["analysis"] and decision(a,1009,policy)==result["decision"],
           "pilot timing and original rejection reproduced")
    print(count,"checks passed")


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as d:
        main(Path(d))
