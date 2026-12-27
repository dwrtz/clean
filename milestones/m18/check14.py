#!/usr/bin/env python3
"""Rebuild the M14 certificate and exercise the concurrent C implementation."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
import atomic,check13,clv,mutex
from check11 import D,E,python
from clv import ROOT,require,sha

FILES=E/"atomic"
PIN="3eccf0fb4f9fcc037b9ff58fb5eacad127061a617d5b506aa0c7519de43ad6e0"
RECEIPT="6f8c7ec99063fcd538833a5fed7cc6c3daedb082b5e598fb82a516b444b32a05"


def pins():
    check13.pins()
    require(atomic.frozen(D)==PIN,"M14 verifier changed")
    atomic.preflight(FILES,PIN)
    raw=(FILES/"receipt.json").read_bytes()
    r=json.loads(raw)
    require(sha(raw)==RECEIPT and r["dispatch_receipt"]==check13.RECEIPT,"M14 receipt mismatch")
    require(len(r["axioms"])==178,"missing checked declarations")
    require((FILES/"dispatch.o").read_bytes()==(E/"dispatch/dispatch.o").read_bytes(),"dispatcher")
    require((FILES/"atomic_map.c").read_bytes()==(ROOT/"runtime/atomic_map.c").read_bytes(),"C source")
    return r


def demo():
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        cmd=["gcc","-std=c17","-O3","-Wall","-Wextra","-Werror","-pthread","-I",str(ROOT)]
        for build in (FILES/"atomic_map.o",ROOT/"runtime/atomic_map.c"):
            clv.run([*cmd,str(ROOT/"atomic_example.c"),str(build),"-o","demo"],tmp)
            require(clv.run(["./demo"],tmp)==(E/"atomic-demo.txt").read_bytes(),"demo output")
        print("Example passed against source and archived object")
        clv.run([*cmd,"-DCM_TEST_HOOKS",str(ROOT/"tests/atomic_cases.c"),str(ROOT/"runtime/atomic_map.c"),
                 "-o","cases"],tmp)
        native=clv.run(["./cases"],tmp)
        require(native.count(b"\n")==20 and native==(E/"atomic-cases.txt").read_bytes(),"schedule output")
        code=(FILES/"Checked.lean").read_bytes().split(b"\n#print axioms LF.carry")[0]
        example=(ROOT/"tests/AtomicCases.lean").read_bytes()
        main=(ROOT/"tests/print_cases.lean").read_bytes()
        # Suppress the release audit lines for executable output only.
        code=b"\n".join(row for row in code.splitlines() if not row.startswith(b"#print axioms "))
        (tmp/"Cases.lean").write_bytes(b"\n".join([code,example,main]))
        out=clv.run([clv.LEAN,*clv.LEAN_FLAGS,"--run","Cases.lean"],tmp)
        require(out==native,"C and Lean disagree on reader outcomes")
        print("20 schedules matched native replies, Lean examples and expected results")


def compare(name,receipt):
    data=json.loads(python("tests/atomic_"+name+".py",capture=True))
    require(data["status"]=="pass" and data==json.loads((E/f"atomic-{name}.json").read_bytes()),
            name+" mismatch")
    if name=="extract":
        require(data["extracted"]==receipt["artifacts"]["Reader.lean"],"reader profile")
    if name=="stress":
        require(data["artifacts"]["atomic_map.o"]==receipt["artifacts"]["atomic_map.o"],"wrong object")
    print("Reproduced",name)


def benchmark(receipt):
    for script in ("run","growth"):
        r=json.loads(python("bench14/"+script+".py","--check",capture=True))
        require(r["status"]=="pass" and r["replayed"] and
                r["atomic_sha256"]==receipt["artifacts"]["atomic_map.o"],"failed "+script)
        if script=="run":
            require(r["archives"]==2 and r["recorded_cases"]==96 and r["identical_runner"] and
                    r["throughput_requests"]==368640000 and r["latency_requests"]==184320000 and
                    r["runs"]==r["latency_runs"],"measurement mismatch")
        else:
            require(r["runs"]==6 and r["checkpoints"]==66 and r["unique_inserts"]==589824,"growth mismatch")
        print(script,json.dumps(r,sort_keys=True))


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full",action="store_true")
    a=cli.parse_args()
    r=pins()
    python("-m","unittest","discover","-s","tests")
    python("atomic.py","replay","projects/table","--out","evidence/atomic")
    compare("extract",r)
    if a.full:
        demo()
        compare("stress",r)
        compare("mutations",r)
        benchmark(r)
    pins()
    print("PASS | M9 + M11 + M12 + M13 + M14 |",PIN)


if __name__=="__main__":
    main()
