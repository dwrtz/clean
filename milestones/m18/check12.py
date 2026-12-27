#!/usr/bin/env python3
"""Rebuild the M9, M11 and M12 proofs and check the experiments."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
import batch, check11, clv, mutex
from clv import ROOT, require, sha
from check11 import D, E, python

PIN = "c1230ed177920fef946ec5b3b602d50db0d690c44ea74e700c9d56789affd5a2"
RECEIPT = "ce6d8856ba36bb1d9c856ee0e89ce3c961a8c2e2f798eddcb1cc32c7ba45ff12"
NEG = ["Batch.Negative."+k for k in """
execution_order wrong_order wrong_scatter duplicate_slot early_reply wrong_lock
self_cycle sentinel_and_bounds refused_overwrite
""".split()]
HISTORY = ["CM.Witness.sound","CM.Witness.serial","CM.BatchWitness.certified",
           "CM.BatchWitness.non_atomic"]


def pins():
    check11.pins()
    require(batch.frozen(D)==PIN,"M12 authority changed")
    data = (E/"batch/receipt.json").read_bytes()
    require(sha(data)==RECEIPT,"changed M12 receipt")
    r = json.loads(data)
    require(r["map_receipt"]==check11.RECEIPT,"changed M11 receipt")
    for phase in ("table","map","batch"):
        folder = E/phase
        base = json.loads((folder/"receipt.json").read_bytes())
        require(mutex.digests(folder,base["artifacts"])==base["artifacts"],"changed "+phase+" evidence")
    for file in ("unit.o","allocator.o","ir.json","regions.json","obligations.json","cmap.c"):
        require((E/"batch"/file).read_bytes()==(E/"map"/file).read_bytes(),"changed "+file)


def cases():
    table = json.loads((E/"batch/ir.json").read_bytes())
    names = mutex.table_checks(table)+mutex.THEOREMS+batch.CHECKS+NEG+HISTORY
    tests = ROOT/"tests"
    code = b"\n".join([(E/"batch/Checked.lean").read_bytes(),(tests/"BatchNegative.lean").read_bytes(),
        (tests/"Witness.lean").read_bytes().split(b"#print axioms CM.Witness.sound")[0],
        (tests/"BatchWitness.lean").read_bytes().split(b"def main : IO Unit")[0]])
    with TemporaryDirectory() as directory:
        audit = mutex.prove(Path(directory),code,names)
    extras = {k:audit[k] for k in NEG+HISTORY}
    return code,clv.encode(dict(sha256=sha(code),audit=extras))


def demo():
    with TemporaryDirectory() as directory:
        tmp = Path(directory)
        objects = [str(E/"batch"/name) for name in ("unit.o","allocator.o","batch.o")]
        clv.run(["gcc","-std=c17","-O3","-Wall","-Wextra","-Werror","-pthread",
                 str(ROOT/"batch_example.c"),*objects,"-o","demo"],tmp)
        return clv.run(["./demo"],tmp)


def compare(script,name):
    result = json.loads(python("tests/"+script+".py",capture=True))
    require(result["status"]=="pass" and result==json.loads((E/name).read_bytes()),script+" mismatch")
    print(script,"reproduced")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full",action="store_true")
    a = cli.parse_args()
    pins()
    python("-m","unittest","discover","-s","tests")
    python("batch.py","replay","projects/table","--out","evidence/batch")
    require(cases()[1]==(E/"batch-case-audit.json").read_bytes(),"model checks changed")
    print("9 grouping checks and 4 witness checks passed")
    compare("batch_witness","batch-witness.json")
    if a.full:
        require(demo()==(E/"batch-demo.txt").read_bytes(),"example changed")
        print("Example passed")
        compare("batch_stress","batch-stress.json")
        compare("batch_mutations","batch-mutations.json")
        for name in ("run","repeat"):
            status = json.loads(python("bench/"+name+".py","--check",capture=True))
            require(status["status"]=="pass" and status["identical_runner"] and status["replayed"]
                    and status["recorded_cases"]==60,"invalid timing replay")
            if name=="run":
                require(status["receipt"] and status["runs"]==status["latency_runs"],"wrong benchmark object")
                print("Timed smoke checks",status["runs"],"per pass")
            else:
                require(status["runs"]==2,"missing replication")
                print("Reproduced 60 configurations from both raw archives")
    pins()
    print("PASS | M9 + M11 + M12 |",PIN)


if __name__=="__main__":
    main()
