#!/usr/bin/env python3
"""Replay the M15 release, audit its proof and exercise the C provider."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
import check14,clv,epoch
from check11 import D,E,python
from clv import ROOT,require,sha

FILES=E/"epoch"
PIN="7a9bcb6a574b56a17af279027c76653f4547541a1e60321a8203fa45da798ba3"
RECEIPT="0284ae94716afc47de16704453e516117c92407fc0f7d4216d4d3669c781cdd3"


def pins():
    check14.pins()
    require(epoch.frozen(D)==PIN,"M15 verifier changed")
    epoch.preflight(FILES,PIN)
    raw=(FILES/"receipt.json").read_bytes()
    r=json.loads(raw)
    require(sha(raw)==RECEIPT and r["atomic_receipt"]==check14.RECEIPT,"M15 receipt mismatch")
    require(len(r["axioms"])==213 and all(k in r["axioms"] for k in epoch.CHECKS),"audit inventory")
    require((FILES/"dispatch.o").read_bytes()==(E/"dispatch/dispatch.o").read_bytes(),"dispatcher")
    for name in ["runtime/epoch_map.c","epoch_map.h"]:
        require((FILES/Path(name).name).read_bytes()==(ROOT/name).read_bytes(),"C source or header")
    return r


def demo():
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        cmd=["gcc","-std=c17","-Wall","-Wextra","-Werror","-pthread","-O3","-I",str(ROOT)]
        for build in (FILES/"epoch_map.o",ROOT/"runtime/epoch_map.c"):
            clv.run([*cmd,str(ROOT/"epoch_example.c"),str(build),"-o","demo"],tmp)
            require(clv.run(["./demo"],tmp)==(E/"epoch-demo.txt").read_bytes(),"example output")
        print("Example passed against source and archived object")
        traces=(E/"epoch-cases.txt").read_bytes()
        require(traces.count(b"\n")==448,"missing schedules")
        for build in ([str(FILES/"epoch_map.o")],["-DCM_TEST_HOOKS",str(ROOT/"runtime/epoch_map.c")]):
            clv.run([*cmd,str(ROOT/"tests/epoch_cases.c"),*build,"-o","cases"],tmp)
            require(clv.run(["./cases"],tmp)==traces,"C changed collection decisions")
        # The certificate above is always rechecked, including its audit.
        # Omit its print statements only in this additional runnable test.
        code=(FILES/"Checked.lean").read_bytes()
        code=b"\n".join(row for row in code.splitlines() if not row.startswith(b"#print axioms "))
        (tmp/"Cases.lean").write_bytes(code+b"\n"+(ROOT/"tests/EpochCases.lean").read_bytes())
        out=clv.run([clv.LEAN,*clv.LEAN_FLAGS,"--run","Cases.lean"],tmp)
        require(out==traces,"C and Lean disagree on released generations")
        print("448 passes matched the native object, instrumented source, Lean and expected counts")


def compare(name,r):
    data=json.loads(python("tests/epoch_"+name+".py",capture=True))
    require(data["status"]=="pass" and data==json.loads((E/f"epoch-{name}.json").read_bytes()),
            name+" mismatch")
    if name=="extract":
        require(data["extracted"]==r["artifacts"]["Scan.lean"],"scan profile")
    if name=="stress":
        require(data["artifacts"]["epoch_map.o"]==r["artifacts"]["epoch_map.o"],"wrong object")
    print("Reproduced",name)


def benchmark(receipt):
    r=json.loads(python("bench15/run.py","--check",capture=True))
    require(r["status"]=="pass" and r["replayed"] and r["epoch_sha256"]==receipt["artifacts"]["epoch_map.o"]
            and r["atomic_sha256"]==sha((E/"atomic/atomic_map.o").read_bytes()),"benchmark provider")
    require(r["archives"]==2 and r["trials"]==600 and r["smoke_trials"]==42 and r["online_trials"]==192
            and r["released_before_stop"]==r["released_during_pass"]==12288 and r["released_after_join"]==0
            and r["throughput_reads"]==1561627072 and r["latency_reads"]==524320768
            and r["throughput_writes"]==r["latency_writes"]==35389440,"measurement mismatch")
    print("Benchmark",json.dumps(r,sort_keys=True))
    python("bench15/view.py","--check")


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full",action="store_true")
    a=cli.parse_args()
    r=pins()
    python("-m","unittest","discover","-s","tests")
    python("epoch.py","replay","projects/table","--out","evidence/epoch")
    compare("extract",r)
    if a.full:
        demo()
        compare("stress",r)
        compare("mutations",r)
        benchmark(r)
    pins()
    print("PASS | M9 + M11 + M12 + M13 + M14 + M15 |",PIN)


if __name__=="__main__":
    main()
