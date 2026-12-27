#!/usr/bin/env python3
"""Replay the M17 release, audit its proof and exercise the C provider."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
import check16,clv,segmented
from check11 import D,E,python
from clv import ROOT,require,sha

FILES=E/"segmented"
PIN="e92c8f5b11011bf690fa7daa1d00eabd4277c13614fec7a9b4333a58f4bf9f64"
RECEIPT="1d2d7964c0aa96fcfb10a3b0addfb65987140aa2ed443b569e0889d339242d0b"


def pins():
    check16.pins()
    require(segmented.frozen(D)==PIN,"M17 verifier changed")
    segmented.preflight(FILES,PIN)
    raw=(FILES/"receipt.json").read_bytes()
    r=json.loads(raw)
    require(sha(raw)==RECEIPT and r["incremental_receipt"]==check16.RECEIPT,"M17 receipt mismatch")
    require(len(r["axioms"])==275 and all(k in r["axioms"] for k in segmented.CHECKS),"audit inventory")
    require((FILES/"dispatch.o").read_bytes()==(E/"dispatch/dispatch.o").read_bytes(),"dispatcher")
    for name in ["runtime/segmented_map.c","segmented_map.h"]:
        require((FILES/Path(name).name).read_bytes()==(ROOT/name).read_bytes(),"C source or header")
    return r


def demo():
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        cmd=["gcc","-std=c17","-Wall","-Wextra","-Werror","-pthread","-O3","-I",str(ROOT)]
        for build in (FILES/"segmented_map.o",ROOT/"runtime/segmented_map.c"):
            clv.run([*cmd,str(ROOT/"segmented_example.c"),str(build),"-o","demo"],tmp)
            require(clv.run(["./demo"],tmp)==(E/"segmented-demo.txt").read_bytes(),"example output")
        print("Example passed against source and archived object")
        traces=(E/"segmented-cases.txt").read_bytes()
        require(traces.count(b"\n")==27648,"missing schedules")
        clv.run([*cmd,"-DCM_TEST_HOOKS",str(ROOT/"tests/segmented_cases.c"),
                 str(ROOT/"runtime/segmented_map.c"),"-o","cases"],tmp)
        require(clv.run(["./cases"],tmp)==traces,"C changed migration decisions")
        # The import-free extra test needs only the checked schedule and
        # two work functions. The complete proof is replayed separately.
        model=(ROOT/"core/SegmentedPlan.lean").read_bytes()
        work=model[model.index(b"def initWork"):model.index(b"theorem budget")]
        (tmp/"Cases.lean").write_bytes(b"\n".join([
            b"import Std",(FILES/"Schedule.lean").read_bytes(),
            b"namespace Inc",work,b"end Inc",(ROOT/"tests/SegmentedCases.lean").read_bytes()]))
        out=clv.run([clv.LEAN,*clv.LEAN_FLAGS,"--run","Cases.lean"],tmp)
        require(out==traces,"C and Lean disagree on scheduled work")
        print("27648 writes matched the instrumented C program and Lean schedule")
        clv.run([*cmd,str(ROOT/"dispatch_example.c"),str(FILES/"segmented_map.o"),
                 str(FILES/"dispatch.o"),"-o","queued"],tmp)
        require(clv.run(["./queued"],tmp)==(E/"dispatch-demo.txt").read_bytes(),"M13 client changed")


def compare(name,r):
    data=json.loads(python("tests/segmented_"+name+".py",capture=True))
    require(data["status"]=="pass" and data==json.loads((E/f"segmented-{name}.json").read_bytes()),
            name+" mismatch")
    if name=="extract":
        require(data["extracted"]==r["artifacts"]["Schedule.lean"],"scan profile")
    if name=="stress":
        require(data["artifacts"]["segmented_map.o"]==r["artifacts"]["segmented_map.o"],"wrong object")
    if name in ("extract","mutations"):
        require(len(data["rejected"])=={"extract":170,"mutations":43}[name],"incomplete rejection set")
    print("Reproduced",name)


def benchmark(receipt):
    r=json.loads(python("bench17/run.py","--check",capture=True))
    require(r["status"]=="pass" and r["replayed"] and
            r["segmented_sha256"]==receipt["artifacts"]["segmented_map.o"]
            and r["incremental_sha256"]==sha((E/"incremental/incremental_map.o").read_bytes())
            and r["epoch_sha256"]==sha((E/"epoch/epoch_map.o").read_bytes())
            and r["control_sha256"]=="196abf939956bfb3a44dd2356795f3fb4c5907d884642ff35619c3a1273a0158",
            "benchmark provider")
    require(r["archives"]==2 and r["trials"]==768 and r["smoke_trials"]==48 and r["online_trials"]==384
            and r["released_before_stop"]==r["released_during_pass"]==9957 and r["released_after_join"]==155
            and r["throughput_reads"]==3613194624 and r["latency_reads"]==817327424
            and r["throughput_writes"]==r["latency_writes"]==80740352
            and r["checkpoints"]==168 and r["segment_steps_timed"]==310080
            and r["cutovers_timed"]==10112,"measurement mismatch")
    print("Benchmark",json.dumps(r,sort_keys=True))
    python("bench17/view.py","--check")


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full",action="store_true")
    a=cli.parse_args()
    r=pins()
    python("-m","unittest","discover","-s","tests")
    python("segmented.py","replay","projects/table","--out","evidence/segmented")
    compare("extract",r)
    if a.full:
        demo()
        compare("stress",r)
        compare("mutations",r)
        benchmark(r)
    pins()
    print("PASS | M9 + M11 + M12 + M13 + M14 + M15 + M16 + M17 |",PIN)


if __name__=="__main__":
    main()
