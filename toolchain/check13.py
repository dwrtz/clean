#!/usr/bin/env python3
"""Replay CLean M13, including the complete M9/M11/M12 proof chain."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
import check12,clv,dispatch,mutex
from check11 import D,E,python
from clv import ROOT,require,sha

PIN="2f20acfe4d2f9c321189d1b184406432748e2631af8547fe5d43dbe1b390dfd4"
RECEIPT="a0466f740db8e0335aecde785eaaff99553e8f29822b7f220385d5ac20bf47c7"
FILES=E/"dispatch"


def pins():
    check12.pins()
    require(dispatch.frozen(D)==PIN,"M13 verifier changed")
    dispatch.preflight(FILES,PIN)
    raw=(FILES/"receipt.json").read_bytes()
    r=json.loads(raw)
    require(sha(raw)==RECEIPT and r["batch_receipt"]==check12.RECEIPT,"changed M13 receipt")
    require(len(r["axioms"])==122,"missing checks")
    for name in dispatch.batch.INVENTORY-{"receipt.json","Checked.lean"}:
        require((FILES/name).read_bytes()==(E/"batch"/name).read_bytes(),"M12 artifact differs")
    return r


def demo():
    with TemporaryDirectory() as folder:
        tmp=Path(folder)
        c=["gcc","-std=c17","-O3","-Wall","-Wextra","-Werror","-pthread","-I",str(ROOT),
           str(ROOT/"dispatch_example.c")]
        for build in [[FILES/f for f in ("unit.o","allocator.o","batch.o","dispatch.o")],
                      [ROOT/f for f in ("runtime/dispatch.c","runtime/batch.c",
                                        "projects/table/unit.c","runtime/allocator.c")]]:
            clv.run([*c,*map(str,build),"-o","example"],tmp)
            require(clv.run(["./example"],tmp)==(E/"dispatch-demo.txt").read_bytes(),"wrong replies")
    print("Example passed from source and bound objects")


def compare(name):
    result=json.loads(python(f"tests/dispatch_{name}.py",capture=True))
    require(result["status"]=="pass" and result==json.loads((E/f"dispatch-{name}.json").read_bytes()),
            name+" mismatch")
    print("Reproduced",name)


def bench(receipt):
    for script in ["run","repeat","confirm","clock"]:
        result=json.loads(python(f"bench13/{script}.py","--check",capture=True))
        require(result["status"]=="pass" and result["replayed"],"bad replay "+script)
        if script=="run":
            require(result["runs"]==27 and result["identical_runner"] and
                    result["dispatch_sha256"]==receipt["artifacts"]["dispatch.o"],"different binary")
        elif script=="repeat":
            require(result["requests"]==429981696 and result["recorded_cases"]==270 and
                    result["runs"]==2 and result["identical_runner"],"missing experiment")
        elif script=="clock":
            require(result["requests"]==3538944 and result["rounds"]==27,"missing timing control")
        elif script=="confirm":
            require(result["requests"]==21233664 and result["rounds"]==27 and
                    result["runs"]==2,"missing follow-up")
        print(script,json.dumps(result,sort_keys=True))
    python("bench13/lab.py","--check")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--full",action="store_true")
    args=p.parse_args()
    receipt=pins()
    python("-m","unittest","discover","-s","tests")
    python("dispatch.py","replay","projects/table","--out","evidence/dispatch")
    compare("compare")
    if args.full:
        demo()
        compare("stress")
        compare("mutations")
        bench(receipt)
    pins()
    print("PASS | M9 + M11 + M12 + M13 |",PIN)


if __name__=="__main__":
    main()
