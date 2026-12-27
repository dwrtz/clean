#!/usr/bin/env python3
"""Reproduce the six bundles, proof audits and, with --full, the native tests."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
import clv
import fj
from clv import ROOT, require, sha

PIN = "3ea96f9d448c32d86d12b431bcb6eecbccdcd73ce391cb0adb6bc489db51d8e4"
LOCK = "a6782f33f01e84984d4dcb0307eac929f81c2633b2225691f6f3ea6dbb635210"
RECEIPT = "e1630571657e6d2e7396c20abf93075693caef876e8f57de4567660f1a880e09"
E = ROOT/"evidence"
SCHEDULE_TESTS = ["retry_after_denial","launch_without_storage","join_unfinished",
                  "free_before_join","work_before_launch","publish_without_work","wrong_tail"]


def pins():
    require(fj.frozen()==PIN,"unexpected fork-join verifier")
    require(sha((ROOT/"projects/clip/fork.lock").read_bytes())==LOCK,"unexpected parallel contract")
    require(sha((E/"clip/receipt.json").read_bytes())==RECEIPT,"unexpected receipt")


def run(*args,read=False):
    proc = subprocess.run([sys.executable,"-B",*args],cwd=ROOT,check=True,
                          stdout=subprocess.PIPE if read else None,timeout=420)
    return proc.stdout


def negatives():
    from tests import refute
    files = refute.generate()
    require(files=={f.name:f.read_bytes() for f in (E/"refutations").iterdir()},"worker counterexamples")
    names = ["Case_"+case+".Project.F_clip_chunk.refuted" for case in refute.TESTS]
    names.extend("FJ.BadSchedules."+name for name in SCHEDULE_TESTS)
    parts = [files["Refutations.lean"]]
    parts.extend((ROOT/mod).read_bytes().removeprefix(b"import Std\n") for mod in fj.LIB)
    parts.append((ROOT/"tests/BadSchedules.lean").read_bytes())
    code = b"\n".join(parts)
    with tempfile.TemporaryDirectory() as work:
        p = Path(work)/"Negative.lean"
        p.write_bytes(code)
        audit = fj.audit(names,clv.run([clv.LEAN,*clv.LEAN_FLAGS,p.name],p.parent))
    return code,clv.encode(dict(sha256=sha(code),axioms=audit))


def demo():
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)
        clv.run(["gcc","-std=c17","-Wall","-Wextra","-Werror","-O3","-pthread",
                 str(ROOT/"example.c"),str(E/"clip/unit.o"),str(E/"clip/launcher.o"),"-o","example"],path)
        return clv.run(["./example"],path)


def full():
    require(demo()==(E/"demo.txt").read_bytes(),"native example changed")
    print("Example passed")
    for name in ["stress","differential","mutations"]:
        actual = json.loads(run("tests/"+name+".py",read=True))
        require(actual==json.loads((E/(name+".json")).read_bytes()),name+" mismatch")
        print(name,"reproduced")
    b = json.loads(run("bench/run.py","--check",read=True))
    require(b["status"]=="pass" and b["receipt"] and b["replayed"] and
            b["identical_runner"] and b["recorded_cases"]==33,"benchmark mismatch")
    print("Timing statistics for",b["recorded_cases"],"cases reproduced,",b["runs"],"smoke cases passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true")
    args = parser.parse_args()
    pins()
    run("-m","unittest","discover","-s","tests")
    for src in ["fixtures/min","fixtures/probe","fixtures/fill","fixtures/pair","projects/table","projects/clip"]:
        name = Path(src).name
        run("fj.py" if name=="clip" else "clv.py","replay",src,"--out","evidence/"+name)
        r = json.loads((E/name/"receipt.json").read_bytes())
        require(r["annotations_erased_object"]==r["artifacts"]["unit.o"],"annotation erasure mismatch")
    code,audit = negatives()
    require(code==(E/"Negative.lean").read_bytes() and audit==(E/"negative-audit.json").read_bytes(),
            "combined negative examples changed")
    print("Lean checked 8 worker refutations and 7 scheduler examples")
    if args.full:
        full()
    pins()
    print("PASS | 6 bundles | fork-join verifier",PIN)


if __name__=="__main__":
    main()
