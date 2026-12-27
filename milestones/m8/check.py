"""Replay the frozen local snapshot and verify its evidence from sources."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import clv
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PIN = "d51232d38eb6ae2a0b37987f1ddabbd88cc8c1ffe8620d72b6cb2ee3a55e5b9e"
UNITS = ["fixtures/min","fixtures/fill","fixtures/probe","fixtures/pair","projects/table"]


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


def compatibility(root, count):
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
    require(len(results)==count,"unexpected unit count")
    return results


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--fresh",action="store_true",help="rebuild proofs locally without requiring historical object bytes")
    ap.add_argument("--full",action="store_true",help="also check native tests, perturbations and timing analysis")
    ap.add_argument("--m6",type=Path,help="optional path to unpacked M6 directory")
    ap.add_argument("--m7",type=Path,help="optional path to unpacked M7 directory")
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
            if r["schema"]>=2:
                require("Project.lifetime" in r["axioms"],"missing lifetime closure")
            if r["schema"]==3:
                require("Project.accounted" in r["axioms"],"missing accounting closure")
    check_retry()
    run("tests/refute.py")
    if args.full:
        check_demo()
        for label,argv in [("stress",["tests/stress.py"]),("mutations",["tests/mutations.py"]),
                           ("differential",["-m","tests.cases"])]:
            report=json.loads(run(*argv,read=True))
            require(report==json.loads((ROOT/"evidence"/(label+".json")).read_text()),label+" mismatch")
            print(label+" reproduced",flush=True)
        require((ROOT/"bench/results.json").is_file(), "missing recorded timing data")
        run("bench/run.py","--check")
    for key,old,count in [("m6",args.m6,10),("m7",args.m7,6)]:
        if old:
            require(compatibility(old.resolve(),count)==json.loads((ROOT/f"evidence/{key}.json").read_text()),
                    key+" results changed")
            print(key.upper()+" compatibility reproduced")
    check_verifier()
    print("PASS | 5 units | authority "+PIN[:12])


def check_retry():
    files,unit=clv.read_project(ROOT/"projects/table")
    src=clv.emit.generate(unit,files["Spec.lean"].decode(),files["Proof.lean"].decode()).encode()
    require(src==(ROOT/"evidence/table/Checked.lean").read_bytes(),"mismatched Lean model")
    with TemporaryDirectory() as work:
        tmp=Path(work)
        (tmp/"Table.lean").write_bytes(src+(ROOT/"clients/Retry.lean").read_bytes())
        out=clv.run([clv.LEAN,*clv.LEAN_FLAGS,"Table.lean"],tmp)
        require(out==(ROOT/"evidence/client-audit.txt").read_bytes(),"unexpected retry audit")
        lines=out.decode().splitlines()
        names=["F_table_put.second_failure","maps_unique","Retry.failures","Retry.recover","Retry.collision"]
        require(len(lines)==13,"missing retry declarations")
        for name,line in zip(names,lines[-len(names):]):
            head=f"'Project.{name}' "
            require(line.startswith(head),"wrong client declaration")
            msg=line[len(head):]
            if msg=="does not depend on any axioms":
                continue
            require(msg.startswith("depends on axioms: [") and msg.endswith("]"),"unexpected axiom output")
            require(set(msg.split("[",1)[1][:-1].split(", ")) <= clv.ALLOWED,"unapproved client axiom")
    print("Rollback and retry theorems checked",flush=True)


def check_demo():
    with TemporaryDirectory() as work:
        exe=Path(work)/"demo"
        subprocess.run(["gcc","-std=c17","-Wall","-Wextra","-Werror","-O3","demo.c",
                        "evidence/table/unit.o","runtime/tracking.c","-o",exe],cwd=ROOT,check=True)
        require(subprocess.check_output([exe])==(ROOT/"evidence/demo.txt").read_bytes(),"demo mismatch")
    print("Allocation failure demo reproduced",flush=True)


if __name__=="__main__":
    main()
