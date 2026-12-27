#!/usr/bin/env python3
"""CLean M10. Verify a worker and a locked fork-join contract in one Lean file."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
import clv
from clv import ROOT, require, sha, encode, run

TRUST = ROOT/"fork-authority.json"
LIB = ["core/Partition.lean", "core/Lifecycle.lean", "core/Interleave.lean", "core/Schedule.lean"]
FILES = ["fj.py", "runtime/fork.c.in", "parallel_clip.h", *LIB]
FLAGS = [clv.frontend.FLAGS[0], "-std=c17", "-O3", "-fno-lto", "-pthread", "-Wall", "-Wextra", "-Werror"]
# One supported ABI and one reviewed application. Extension requires its own locked goal.
PROFILE = dict(schema=1, entry="parallel_clip", worker="clip_chunk", partition="balanced-prefix",
               fallback="caller-suffix", reduce="sum",
               access=["shared-read", "exclusive-write", "length", "scalar"])
CHECKS = [
    "FJ.cut_arithmetic", "FJ.coverage", "FJ.exclusive", "FJ.reduction", "FJ.safe_bytes",
    "FJ.plan_spec", "FJ.plan_success", "FJ.plan_denied", "FJ.life_safe", "FJ.released",
    "FJ.closed", "FJ.Kernel.invariants", "FJ.Kernel.correct", "FJ.Kernel.history_closed",
    "FJ.Kernel.history_progress", "FJ.Kernel.event_cost", "FJ.Kernel.event_bound",
    "FJ.Kernel.joined_total", "FJ.Kernel.live_child", "FJ.Kernel.commute", "FJ.Kernel.diamond",
    "FJ.Kernel.closable", "Project.F_clip_chunk.step_exact", "Project.F_clip_chunk.exact_run",
    "Project.Clip.proved", "Project.parallel_clip_checked"
]
WORKER_CHECKS = ["Project.checked_clip_chunk", "Project.possible_clip_chunk"]


def authority():
    return encode(dict(schema=1, base=clv.frozen(), launcher_flags=FLAGS,
                       files={name:sha((ROOT/name).read_bytes()) for name in FILES}))


def frozen():
    expected = TRUST.read_bytes()
    require(expected == authority(), "fork-join verifier or launcher differs from fork-authority.json")
    return sha(expected)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj)==len(pairs), "duplicate manifest field")
    return obj


def footprint(unit):
    """Check the actual loop's memory accesses before grouping one iteration as a step."""
    require(unit["schema"]==1 and unit["record"] is None and len(unit["functions"])==1,
            "expected a single flat worker")
    f = unit["functions"][0]
    require(f["name"]==PROFILE["worker"] and f["ret"]=="u64" and f["locals"]==["i","count"]
            and [(p["name"],p["type"]) for p in f["params"]]==
            [("src","ro"),("dst","rw"),("n","u64"),("ceiling","u64")], "unsupported worker ABI")
    def clean(x):
        if isinstance(x,list):
            return [clean(y) for y in x]
        if isinstance(x,dict):
            return {k:clean(y) for k,y in x.items() if k!="at"}
        return x
    def get(name):
        return dict(op="get",type="u64",name=name)
    def lit(n):
        return dict(op="lit",type="u64",value=n)
    def assign(name,val):
        return dict(op="set",name=name,value=val)
    b = clean(f["body"])
    i = get("i")
    require(len(b)==4 and b[:2]==[assign("i",lit(0)),assign("count",lit(0))]
            and b[-1]==dict(op="return",value=get("count")) and b[2]["op"]=="while"
            and b[2]["cond"]==dict(op="<",type="bool",a=i,b=get("n")), "unsupported worker loop")
    body = b[2]["body"]
    require(body and body[-1]==assign("i",dict(op="+",type="u64",a=i,b=lit(1))),
            "expected one final cursor increment")
    def expression(x):
        op = x["op"]
        if op == "load":
            require(x["name"]=="src" and x["index"]==i, "load must be src[i]")
        elif op not in ("get","lit"):
            require(op in clv.emit.OPS, "unsupported worker expression")
            for key in ("a","b"):
                if key in x:
                    expression(x[key])
    def stores(stmts):
        count = 0
        for x in stmts:
            if x["op"]=="if":
                expression(x["cond"])
                p, q = stores(x["yes"]), stores(x["no"])
                require(p==q, "branches must store equally often")
                count += p
            elif x["op"]=="store":
                require(x["name"]=="dst" and x["index"]==i, "store must be dst[i]")
                expression(x["value"])
                count += 1
            else:
                require(x["op"]=="set" and x["name"]=="count", "unexpected worker statement")
                expression(x["value"])
        return count
    require(stores(body[:-1])==1, "expected exactly one store per iteration")


def read(d):
    files, unit = clv.read_project(d)
    for name in ["contract.lock","fork.json","Goal.lean","Parallel.lean"]:
        files[name] = (d/name).read_bytes()
    require("Proof.lean" in files, "worker proof required")
    require(files["contract.lock"]==clv.contract(files,unit), "worker specification or ABI changed")
    profile = json.loads(files["fork.json"].decode(), object_pairs_hook=unique)
    require(profile==PROFILE and type(profile["schema"]) is int, "unsupported fork-join profile")
    footprint(unit)
    lock = encode(dict(schema=1, profile=profile, worker_lock=sha(files["contract.lock"]),
                       parallel_contract=sha(files["Goal.lean"])))
    return files, unit, lock


def checked_inputs(d):
    files, unit, lock = read(d)
    files["fork.lock"] = (d/"fork.lock").read_bytes()
    require(files["fork.lock"]==lock, "fork-join goal or lock changed")
    return files, unit


def generate(files,unit):
    worker = clv.emit.generate(unit, files["Spec.lean"].decode(), files["Proof.lean"].decode())
    common = [(ROOT/name).read_text().removeprefix("import Std\n") for name in LIB]
    app = [clv.emit.client(files[name].decode()) for name in ("Goal.lean","Parallel.lean")]
    # Type-check the submitted theorem against the locked statement independently.
    bind = "theorem Project.parallel_clip_checked : Project.Clip.Certificate := Project.Clip.proved"
    return "\n".join([worker,*common,*app,bind,*("#print axioms "+name for name in CHECKS),""]).encode()


def audit(names,stdout):
    log = " ".join(stdout.decode().split())
    closures = {}
    for name in names:
        m = re.match(re.escape("'"+name+"' ")+
                     r"(?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", log)
        require(m, f"missing or unexpected audit for {name}: {log[:300]}")
        used = set(m[1].split(", ")) if m[1] else set()
        require(used<=clv.ALLOWED, f"unapproved axioms in {name}: {used-clv.ALLOWED}")
        closures[name] = sorted(used)
        log = log[m.end():].strip()
    require(not log, "unexpected proof output")
    return closures


def verify(d,pin):
    files, unit = checked_inputs(d)
    raw = files["unit.c"]
    code = generate(files,unit)
    launch = (ROOT/"runtime/fork.c.in").read_bytes()
    for key in ["entry","worker"]:
        launch = launch.replace(("@"+key.upper()+"@").encode(),PROFILE[key].encode())
    with tempfile.TemporaryDirectory() as path:
        tmp = Path(path)
        versions = clv.tools(tmp)
        pp, obj = clv.compile_unit(tmp,raw)
        erased = re.sub(rb"/\*@ contract [A-Za-z0-9_.]+; @\*/", b"", raw)
        pp2, obj2 = clv.compile_unit(tmp,erased)
        require(pp==pp2 and obj==obj2, "worker annotations affect code")
        (tmp/"launcher.c").write_bytes(launch)
        run([clv.frontend.CLANG,*FLAGS,"-c","launcher.c","-o","launcher.o"],tmp)
        (tmp/"Checked.lean").write_bytes(code)
        log = run([clv.LEAN,*clv.LEAN_FLAGS,"Checked.lean"],tmp)
        closures = audit(WORKER_CHECKS+CHECKS,log)
        bundle = {"Checked.lean":code,"unit.o":obj,"launcher.c":launch,
                  "launcher.o":(tmp/"launcher.o").read_bytes(),"ir.json":encode(unit),
                  "obligations.json":encode(clv.sites(unit,raw))}
    require(pin==frozen() and checked_inputs(d)==(files,unit), "inputs changed during verification")
    report = dict(schema=1,verifier=pin,base=clv.frozen(),profile=PROFILE,
                  toolchain={**versions,"launcher_flags":FLAGS},
                  inputs={k:sha(v) for k,v in files.items()},artifacts={k:sha(v) for k,v in bundle.items()},
                  preprocessed=sha(pp),annotations_erased_object=sha(obj2),axioms=closures,
                  trusted_launch_template=sha((ROOT/"runtime/fork.c.in").read_bytes()))
    bundle["receipt.json"] = encode(report)
    return bundle


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="cmd",required=True)
    sub.add_parser("freeze")
    for cmd in ["lock","emit","verify","replay"]:
        q = sub.add_parser(cmd)
        q.add_argument("project",type=Path)
        if cmd in ("verify","replay"):
            q.add_argument("--out",type=Path,required=cmd=="replay")
    a = p.parse_args()
    if a.cmd=="freeze":
        with TRUST.open("xb") as out:
            out.write(authority())
        print("Frozen",frozen())
        return
    pin = frozen()
    if a.cmd=="lock":
        with_data = read(a.project)[2]
        with (a.project/"fork.lock").open("xb") as out:
            out.write(with_data)
        print("Locked",a.project/"fork.lock")
        return
    if a.cmd=="emit":
        sys.stdout.buffer.write(generate(*checked_inputs(a.project)))
        return
    bundle = verify(a.project,pin)
    if a.cmd=="replay":
        require(set(x.name for x in a.out.iterdir())==set(bundle), "evidence inventory mismatch")
        for name,content in bundle.items():
            require((a.out/name).read_bytes()==content,"replay differs for "+name)
    elif a.out:
        a.out.mkdir(parents=True,exist_ok=False)
        for name,content in bundle.items():
            (a.out/name).write_bytes(content)
    print(a.cmd,"OK",PROFILE["entry"],sha(bundle["receipt.json"]))


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError,KeyError,TypeError,subprocess.TimeoutExpired) as exc:
        print("REJECTED",exc,file=sys.stderr)
        sys.exit(1)
