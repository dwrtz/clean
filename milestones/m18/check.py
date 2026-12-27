#!/usr/bin/env python3
"""Rebuild the M18 proof, three provider objects and release evidence."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
import check17,clv,delayed
from check11 import D,E,python
from clv import ROOT,require,sha

FILES=E/"delayed"
PIN="9303ecf9add7ee055e58d6fb1a262f812d7cd5ba1475522066657be73cfa1380"
RECEIPT="58d4289d738747bb55b319d59c070aaebd98580debe746f38c46c28e0fb5983d"


def pins():
    prior=check17.pins()
    require(delayed.frozen(D)==PIN,"M18 verifier changed")
    delayed.preflight(FILES,PIN)
    raw=(FILES/"receipt.json").read_bytes()
    r=json.loads(raw)
    require(sha(raw)==RECEIPT and r["segmented_receipt"]==check17.RECEIPT,"M18 receipt mismatch")
    require(r["prior_proof"]==prior["artifacts"]["Checked.lean"] and
            r["toolchain"]==prior["toolchain"],"prior proof or toolchain changed")
    inherited={k:v for k,v in prior["axioms"].items() if not k.startswith("Inc.")}
    require(len(inherited)==213 and len(r["axioms"])==265 and
            all(r["axioms"][k]==v for k,v in inherited.items()) and
            all(k in r["axioms"] for k in delayed.CHECKS),"audit inventory")
    require((FILES/"dispatch.o").read_bytes()==(E/"dispatch/dispatch.o").read_bytes(),"dispatcher")
    require(r["annotations_erased_object"]==sha((E/"table/unit.o").read_bytes()),"worker changed")
    for name in ["runtime/delayed_map.c","delayed_map.h"]:
        require((FILES/Path(name).name).read_bytes()==(ROOT/name).read_bytes(),"C source or header")
    return r


def demo():
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        cmd=["gcc","-std=c17","-Wall","-Wextra","-Werror","-pthread","-O3","-I",str(ROOT)]
        traces=(E/"delayed-cases.txt").read_bytes()
        require(traces.count(b"\n")==82944,"missing schedules")
        lines=[]
        for flags,name in zip(delayed.extract.FLAGS,delayed.OBJECTS,strict=True):
            src=ROOT/"runtime/delayed_map.c"
            for build in (FILES/name,src):
                clv.run([*cmd,*flags,str(ROOT/"delayed_example.c"),str(build),"-o","demo"],tmp)
                require(clv.run(["./demo"],tmp)==(E/"delayed-demo.txt").read_bytes(),"example output")
            clv.run([*cmd,*flags,"-DCM_TEST_HOOKS",str(ROOT/"tests/delayed_cases.c"),
                     str(src),"-o","cases"],tmp)
            lines.append(clv.run(["./cases"],tmp))
            clv.run([*cmd,str(ROOT/"dispatch_example.c"),str(FILES/name),
                     str(FILES/"dispatch.o"),"-o","queued"],tmp)
            require(clv.run(["./queued"],tmp)==(E/"dispatch-demo.txt").read_bytes(),"M13 client changed")
        require(b"".join(lines)==traces,"C changed migration decisions")
        model=(ROOT/"core/DelayedPlan.lean").read_bytes()
        work=model[model.index(b"def initWork"):model.index(b"theorem budget")]
        (tmp/"Cases.lean").write_bytes(b"\n".join([
            b"import Std",(FILES/"Schedule.lean").read_bytes(),
            b"namespace Inc",work,b"end Inc",(ROOT/"tests/DelayedCases.lean").read_bytes()]))
        out=clv.run([clv.LEAN,*clv.LEAN_FLAGS,"--run","Cases.lean"],tmp)
        require(out==traces,"C and Lean disagree on scheduled work")
        print("82944 writes matched C and Lean across three profiles. Examples and dispatcher passed.")


def compare(name,r):
    data=json.loads(python("tests/delayed_"+name+".py",capture=True))
    require(data["status"]=="pass" and data==json.loads((E/f"delayed-{name}.json").read_bytes()),name+" mismatch")
    if name=="extract":
        require(data["extracted"]==r["artifacts"]["Schedule.lean"],"scan profile")
    if name=="stress":
        require(data["executables"]==36 and all(data["artifacts"][k]==r["artifacts"][k]
                for k in (*delayed.OBJECTS,"dispatch.o")),"native object or execution count")
    if name in ("extract","mutations"):
        require(len(data["rejected"])=={"extract":128,"mutations":54}[name],"incomplete rejection set")
    print("Reproduced",name)


def benchmark(receipt):
    r=json.loads(python("bench18/run.py","--check",capture=True))
    for impl,path in [("epoch","epoch/epoch_map.o"),("incremental","incremental/incremental_map.o"),
                      ("segmented","segmented/segmented_map.o")]:
        require(r[impl+"_sha256"]==sha((E/path).read_bytes()),"baseline mismatch")
    for impl,name in zip(["delayed","fast","smooth"],delayed.OBJECTS,strict=True):
        require(r[impl+"_sha256"]==receipt["artifacts"][name],"benchmark object")
    require(r["status"]=="pass" and r["replayed"] and r["archives"]==2 and r["trials"]==648 and
            r["smoke_trials"]==108 and r["online_trials"]==216 and r["accounting_trials"]==72 and
            r["released_before_stop"]==5533 and r["released_during_pass"]==5540 and r["released_after_join"]==148 and
            r["throughput_reads"]==2314710848 and r["latency_reads"]==540703168 and
            r["fixed_reads"]==792723456 and r["fixed_latency_reads"]==198180864 and
            r["throughput_writes"]==r["latency_writes"]==45416448 and
            r["checkpoints"]==264 and r["segment_steps_timed"]==45984 and
            r["cutovers_timed"]==5688,"measurement mismatch")
    print("Benchmark",json.dumps(r,sort_keys=True))
    python("bench18/cpu.py","--check")
    python("bench18/view.py","--check")


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full",action="store_true")
    a=cli.parse_args()
    r=pins()
    # Replays use temporary build directories. Smoke timings are not used
    # in the reported performance comparisons.
    with ThreadPoolExecutor(max_workers=2) as pool:
        verify=pool.submit(python,"delayed.py","replay","projects/table","--out","evidence/delayed")
        unit=pool.submit(python,"-m","unittest","discover","-s","tests")
        jobs=[pool.submit(compare,"extract",r),pool.submit(compare,"reader",r)]
        if a.full:
            jobs.extend([pool.submit(compare,"stress",r),pool.submit(benchmark,r),
                         pool.submit(demo),pool.submit(compare,"mutations",r)])
        for job in [verify,unit,*jobs]:
            job.result()
    pins()
    print("PASS | M18 | 3 profiles | 265 audited declarations |",PIN)


if __name__=="__main__":
    main()
