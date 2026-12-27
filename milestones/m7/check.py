"""Replay the frozen local snapshot and verify its evidence from sources."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PIN = "bab43bd2a792c58c13e7b10a63234873b8723714861f116644d215cfa4601269"
UNITS = ["fixtures/min","fixtures/fill","fixtures/probe","projects/stack","projects/counters","projects/loop"]


def require(test,why):
    if not test:
        raise ValueError(why)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def check_verifier():
    p = ROOT/"authority.json"
    require(digest(p) == PIN,"authority changed")
    files = json.loads(p.read_text())["files"]
    for name, expected in files.items():
        require(digest(ROOT/name)==expected,"verifier changed: "+name)
    saved = json.loads((ROOT/"evidence/freeze.json").read_text())
    require(saved["before"] == saved["after"] == dict(files, **{"authority.json":PIN}), "snapshot discrepancy")


def run(*args,read=False):
    result = subprocess.run([sys.executable,"-B",*args],cwd=ROOT,check=True,
                            stdout=subprocess.PIPE if read else None)
    return result.stdout


def compatibility(root):
    results = {}
    with TemporaryDirectory() as tmp:
        for folder in ("fixtures","projects"):
            for d in sorted((root/folder).iterdir()):
                if not d.is_dir(): continue
                out = Path(tmp)/d.name
                run("clv.py","verify",d.resolve(),"--out",out)
                for name in ("unit.o","Checked.lean","ir.json"):
                    require(digest(out/name)==digest(root/"evidence"/d.name/name),str(d)+" changed "+name)
                results[d.name] = digest(out/"unit.o")
    require(len(results)==10,"expected the ten M6 units")
    return results


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--fresh",action="store_true",help="rebuild proofs locally without requiring historical object bytes")
    ap.add_argument("--full",action="store_true",help="also check native tests, perturbations and timing analysis")
    ap.add_argument("--m6",type=Path,help="optional path to unpacked M6 directory")
    args=ap.parse_args()
    require(not (args.full and args.fresh),"--full needs exact objects")
    check_verifier()
    run("-m","unittest","discover","-s","tests")
    for rel in UNITS:
        out=Path("evidence")/Path(rel).name
        if args.fresh:
            run("clv.py","verify",rel)
        else:
            run("clv.py","replay",rel,"--out",out)
            r=json.loads((ROOT/out/"receipt.json").read_text())
            require(r["verifier"]==PIN and r["annotations_erased_object"]==r["artifacts"]["unit.o"],rel)
            if r["schema"]==2:
                require("Project.lifetime" in r["axioms"],"missing lifetime closure")
    require(digest(ROOT/"projects/loop/contract.lock")==digest(ROOT/"projects/counters/contract.lock"),
            "counter contracts changed")
    run("tests/refute.py")
    if args.full:
        for label,argv in [("stress",["tests/stress.py"]),("mutations",["tests/mutations.py"]),
                           ("differential",["-m","tests.cases"])]:
            report=json.loads(run(*argv,read=True))
            require(report==json.loads((ROOT/"evidence"/(label+".json")).read_text()),label+" mismatch")
            print(label+" reproduced",flush=True)
        run("bench/measure.py","--check","evidence/timing.json")
    if args.m6:
        require(compatibility(args.m6)==json.loads((ROOT/"evidence/m6.json").read_text()),"M6 results changed")
        print("M6 compatibility reproduced")
    check_verifier()
    print("PASS | 6 units | authority "+PIN[:12])


if __name__=="__main__":
    main()
