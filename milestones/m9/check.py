"""Replay M9 using the unchanged M8 verifier, with optional historical M8 checks."""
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


def compatibility(root):
    """Reverify each M8 source with this verifier and compare all three products."""
    require(digest(root/"authority.json")==PIN, "M8 authority changed")
    expected={Path(rel).name for rel in UNITS}
    results={}
    with TemporaryDirectory() as tmp:
        for rel in UNITS:
            d=root/rel
            out=Path(tmp)/d.name
            run("clv.py","verify",d.resolve(),"--out",out)
            hashes={}
            for name in ("unit.o","Checked.lean","ir.json"):
                old=root/"evidence"/d.name/name
                require((out/name).read_bytes()==old.read_bytes(),str(d)+" changed "+name)
                hashes[name]=digest(out/name)
            results[d.name]=hashes
    require(set(results)==expected and len(results)==5,"unexpected M8 units")
    for original,copy in [("projects/table/unit.c","baseline.c"),
                          ("evidence/table/unit.o","baseline.o"),
                          ("evidence/table/receipt.json","baseline-receipt.json")]:
        require((root/original).read_bytes()==(ROOT/"bench"/copy).read_bytes(),
                "benchmark differs from M8 "+original)
    return results


def check_benchmark():
    record=ROOT/"bench/results.json"
    require(record.is_file(), "missing recorded timing data")
    expected=len(json.loads(record.read_bytes())["config"]["cases"])
    report=json.loads(run("bench/run.py","--check",read=True))
    require(report["status"]=="pass" and report["m9_receipt"] is True and report["replayed"] is True,
            "benchmark was not replayed against both receipts")
    require(report["workloads"]==expected>0 and report["runs"]==2*expected,
            "incomplete benchmark replay")
    require(report["identical_runners"] is True,"benchmark executables changed")
    print(json.dumps(report,sort_keys=True),flush=True)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--fresh",action="store_true",help="rebuild proofs locally without requiring historical object bytes")
    ap.add_argument("--full",action="store_true",help="also check native tests, perturbations and timing analysis")
    ap.add_argument("--m8",type=Path,help="also verify all five units from the unpacked M8 directory")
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
        check_benchmark()
    if args.m8:
        require(compatibility(args.m8.resolve())==json.loads((ROOT/"evidence/m8.json").read_text()),
                "recorded M8 compatibility hashes changed")
        print("M8 compatibility reproduced",flush=True)
    check_verifier()
    print("PASS | 5 units | authority "+PIN[:12])


def check_retry():
    files,unit=clv.read_project(ROOT/"projects/table")
    src=clv.emit.generate(unit,files["Spec.lean"].decode(),files["Proof.lean"].decode()).encode()
    require(src==(ROOT/"evidence/table/Checked.lean").read_bytes(),"mismatched Lean model")
    with TemporaryDirectory() as work:
        tmp=Path(work)
        (tmp/"Table.lean").write_bytes(src+(ROOT/"clients/Retry.lean").read_bytes()+(ROOT/"clients/ProbeBound.lean").read_bytes())
        out=clv.run([clv.LEAN,*clv.LEAN_FLAGS,"Table.lean"],tmp)
        require(out==(ROOT/"evidence/client-audit.txt").read_bytes(),"unexpected retry audit")
        lines=out.decode().splitlines()
        names=["F_table_put.second_failure","maps_unique","Retry.failures","Retry.recover","Retry.collision","F_table_get.lookup_bound"]
        require(len(lines)==14,"missing retry declarations")
        for name,line in zip(names,lines[-len(names):]):
            head=f"'Project.{name}' "
            require(line.startswith(head),"wrong client declaration")
            msg=line[len(head):]
            if msg=="does not depend on any axioms":
                continue
            require(msg.startswith("depends on axioms: [") and msg.endswith("]"),"unexpected axiom output")
            require(set(msg.split("[",1)[1][:-1].split(", ")) <= clv.ALLOWED,"unapproved client axiom")
    print("Rollback, retry and lookup bound checked",flush=True)


def check_demo():
    with TemporaryDirectory() as work:
        exe=Path(work)/"demo"
        subprocess.run(["gcc","-std=c17","-Wall","-Wextra","-Werror","-O3","demo.c",
                        "evidence/table/unit.o","runtime/tracking.c","-o",exe],cwd=ROOT,check=True)
        require(subprocess.check_output([exe])==(ROOT/"evidence/demo.txt").read_bytes(),"demo mismatch")
    print("Allocation failure demo reproduced",flush=True)


if __name__=="__main__":
    main()
