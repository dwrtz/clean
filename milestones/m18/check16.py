#!/usr/bin/env python3
"""Replay the M16 release, audit its proof and exercise the C provider."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
import check15,clv,incremental
from check11 import D,E,python
from clv import ROOT,require,sha

FILES=E/"incremental"
PIN="e697c95f022e4906e551e86f33fa7354a0c3178494a2de9217c7537320a17d21"
RECEIPT="c9e131855a4e03e46b690526c43ebcf51026a47f099d965b1fed517921488a0e"


def pins():
    check15.pins()
    require(incremental.frozen(D)==PIN,"M16 verifier changed")
    incremental.preflight(FILES,PIN)
    raw=(FILES/"receipt.json").read_bytes()
    r=json.loads(raw)
    require(sha(raw)==RECEIPT and r["epoch_receipt"]==check15.RECEIPT,"M16 receipt mismatch")
    require(len(r["axioms"])==253 and all(k in r["axioms"] for k in incremental.CHECKS),"audit inventory")
    require((FILES/"dispatch.o").read_bytes()==(E/"dispatch/dispatch.o").read_bytes(),"dispatcher")
    for name in ["runtime/incremental_map.c","incremental_map.h"]:
        require((FILES/Path(name).name).read_bytes()==(ROOT/name).read_bytes(),"C source or header")
    return r


def demo():
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        cmd=["gcc","-std=c17","-Wall","-Wextra","-Werror","-pthread","-O3","-I",str(ROOT)]
        for build in (FILES/"incremental_map.o",ROOT/"runtime/incremental_map.c"):
            clv.run([*cmd,str(ROOT/"incremental_example.c"),str(build),"-o","demo"],tmp)
            require(clv.run(["./demo"],tmp)==(E/"incremental-demo.txt").read_bytes(),"example output")
        print("Example passed against source and archived object")
        traces=(E/"incremental-cases.txt").read_bytes()
        require(traces.count(b"\n")==6912,"missing schedules")
        clv.run([*cmd,"-DCM_TEST_HOOKS",str(ROOT/"tests/incremental_cases.c"),
                 str(ROOT/"runtime/incremental_map.c"),"-o","cases"],tmp)
        require(clv.run(["./cases"],tmp)==traces,"C changed migration decisions")
        # The import-free extra test needs only the checked schedule and
        # two work functions. The complete proof is replayed separately.
        model=(ROOT/"core/IncrementalPlan.lean").read_bytes()
        work=model[model.index(b"def initWork"):model.index(b"theorem budget")]
        (tmp/"Cases.lean").write_bytes(b"\n".join([
            b"import Std",(FILES/"Schedule.lean").read_bytes(),
            b"namespace Inc",work,b"end Inc",(ROOT/"tests/IncrementalCases.lean").read_bytes()]))
        out=clv.run([clv.LEAN,*clv.LEAN_FLAGS,"--run","Cases.lean"],tmp)
        require(out==traces,"C and Lean disagree on scheduled work")
        print("6912 writes matched the instrumented C program and Lean schedule")
        clv.run([*cmd,str(ROOT/"dispatch_example.c"),str(FILES/"incremental_map.o"),
                 str(FILES/"dispatch.o"),"-o","queued"],tmp)
        require(clv.run(["./queued"],tmp)==(E/"dispatch-demo.txt").read_bytes(),"M13 client changed")


def compare(name,r):
    data=json.loads(python("tests/incremental_"+name+".py",capture=True))
    require(data["status"]=="pass" and data==json.loads((E/f"incremental-{name}.json").read_bytes()),
            name+" mismatch")
    if name=="extract":
        require(data["extracted"]==r["artifacts"]["Schedule.lean"],"scan profile")
    if name=="stress":
        require(data["artifacts"]["incremental_map.o"]==r["artifacts"]["incremental_map.o"],"wrong object")
    print("Reproduced",name)


def benchmark(receipt):
    r=json.loads(python("bench16/run.py","--check",capture=True))
    require(r["status"]=="pass" and r["replayed"] and
            r["incremental_sha256"]==receipt["artifacts"]["incremental_map.o"]
            and r["epoch_sha256"]==sha((E/"epoch/epoch_map.o").read_bytes()),"benchmark provider")
    require(r["archives"]==2 and r["trials"]==320 and r["smoke_trials"]==16 and r["online_trials"]==160
            and r["released_before_stop"]==r["released_during_pass"]==5916 and r["released_after_join"]==4
            and r["throughput_reads"]==1236491328 and r["latency_reads"]==322119168
            and r["throughput_writes"]==r["latency_writes"]==30146560
            and r["cutovers_timed"]==5920,"measurement mismatch")
    print("Benchmark",json.dumps(r,sort_keys=True))
    p=json.loads(python("bench16/pages.py","--check",capture=True))
    require(p["status"]=="pass" and p["trials"]==24 and p["checkpoints"]==22 and p["replayed"]
            and p["incremental_sha256"]==r["incremental_sha256"],"fault diagnostic drift")
    print("Memory diagnostic",json.dumps(p,sort_keys=True))
    python("bench16/view.py","--check")


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full",action="store_true")
    a=cli.parse_args()
    r=pins()
    python("-m","unittest","discover","-s","tests")
    python("incremental.py","replay","projects/table","--out","evidence/incremental")
    compare("extract",r)
    if a.full:
        demo()
        compare("stress",r)
        compare("mutations",r)
        benchmark(r)
    pins()
    print("PASS | M9 + M11 + M12 + M13 + M14 + M15 + M16 |",PIN)


if __name__=="__main__":
    main()
