#!/usr/bin/env python3
"""Check the M11 release pins, rebuild both proofs and optionally run native tests."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
import clv
import mutex
from clv import ROOT, require, sha

D = ROOT/"projects/table"
E = ROOT/"evidence"
PIN = "b8659d63e6b66a97a247b01c50b146c0131bef1596a56f6ca1503b9e3ca7a3ef"
RECEIPT = "5ec0823cd70cd8190fc9c663c936b9dccda860b0472e92d7dccac2575f251c5b"
NEG = ["CM.Negative."+k for k in ("same_shard","separate_shards","abandon_waiter",
       "abandon_reply","duplicate_reply","stale_read","changed_on_failure","partial_init","wrong_release")]


def pins():
    require(mutex.frozen(D)==PIN,"verifier or project pin changed")
    raw = (E/"map/receipt.json").read_bytes()
    require(sha(raw)==RECEIPT,"release receipt changed")
    receipt = json.loads(raw)
    require(sha((E/"table/receipt.json").read_bytes())==receipt["table_receipt"],"stale M9 receipt")
    for key in ["unit.o","allocator.o","ir.json","obligations.json","regions.json"]:
        require((E/"map"/key).read_bytes()==(E/"table"/key).read_bytes(),key+" differs from M9")
    require(receipt["annotations_erased_object"]==receipt["artifacts"]["unit.o"],"worker erasure")


def python(*args,capture=False):
    run = subprocess.run([sys.executable,"-B",*args],cwd=ROOT,timeout=480,check=True,
                         stdout=subprocess.PIPE if capture else None)
    return run.stdout


def negatives():
    table = json.loads((E/"map/ir.json").read_bytes())
    names = mutex.table_checks(table)+mutex.THEOREMS+NEG
    code = (E/"map/Checked.lean").read_bytes()+b"\n"+(ROOT/"tests/Negative.lean").read_bytes()
    with TemporaryDirectory() as folder:
        closures = mutex.prove(Path(folder),code,names)
    return clv.encode(dict(sha256=sha(code),audit={k:closures[k] for k in NEG}))


def example():
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        objects = [str(E/"map"/f) for f in ["unit.o","allocator.o","cmap.o"]]
        clv.run(["gcc","-std=c17","-Wall","-Wextra","-Werror","-O3","-pthread",
                 str(ROOT/"example.c"),*objects,"-o","example"],tmp)
        return clv.run(["./example"],tmp)


def compare(label):
    data = json.loads(python("tests/"+label+".py",capture=True))
    require(data["status"]=="pass" and data==json.loads((E/(label+".json")).read_bytes()),
            label+" mismatch")
    print(label,"reproduced")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true")
    args = parser.parse_args()
    pins()
    python("-m","unittest","discover","-s","tests")
    python("clv.py","replay","projects/table","--out","evidence/table")
    python("mutex.py","replay","projects/table","--out","evidence/map")
    require(negatives()==(E/"negative-audit.json").read_bytes(),"negative audit changed")
    print("9 model checks matched")
    compare("witness")
    if args.full:
        require(example()==(E/"demo.txt").read_bytes(),"example changed")
        print("Native example passed")
        compare("stress")
        compare("mutations")
        b = json.loads(python("bench11/run.py","--check",capture=True))
        require(b["status"]=="pass" and b["replayed"] and b["receipt"] and b["identical_runner"]
                and b["recorded_cases"]==36,"benchmark mismatch")
        print("Recomputed 36 distributions,",b["runs"],"smoke cases passed")
    pins()
    print("PASS | M9 + M11 |",PIN)


if __name__=="__main__":
    main()
