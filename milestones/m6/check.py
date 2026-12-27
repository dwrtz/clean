"""Run from an extracted M6 tree. No prior caches, network or package installs needed."""
import argparse
from pathlib import Path
import json
import subprocess
import sys
import hashlib

ROOT = Path(__file__).resolve().parent
PIN = "46efbc6e6fda0ed20a90460326f2bd5454c64fc7ea2ef2479d8efc1bc8ad4f36"
JOBS = ("min", "fill", "bag", "dual", "advance_mod", "advance_if", "linear", "binary", "hybrid", "tuned")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, why):
    if not ok:
        raise ValueError(why)


def run(*args, capture=False):
    return subprocess.run([sys.executable, "-B", *args], cwd=ROOT, check=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def check_pin():
    path = ROOT/"authority.json"
    require(digest(path) == PIN, "unexpected authority")
    for name, sha in json.loads(path.read_text())["files"].items():
        require(digest(ROOT/name) == sha, f"verifier changed in {name}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true", help="also rerun native, differential and mutation tests")
    parser.add_argument("--fresh", action="store_true", help="verify using local tools, skip comparison with archived tool outputs")
    args = parser.parse_args()
    require(not (args.full and args.fresh), "exact object testing requires the archived toolchain")
    check_pin()
    run("-m", "unittest", "discover", "-s", "tests")
    for name in JOBS:
        folder = Path("fixtures" if name in ("min","fill") else "projects") / name
        out = Path("evidence") / name
        if args.fresh:
            run("clv.py", "verify", folder)
        else:
            run("clv.py", "replay", folder, "--out", out)
            r = json.loads((ROOT/out/"receipt.json").read_text())
            require(r["verifier"] == PIN and r["artifacts"]["unit.o"] == r["annotations_erased_object"],
                    "identity check failed")
    for names in [("linear", "binary", "hybrid", "tuned"), ("advance_mod", "advance_if")]:
        require(len({digest(ROOT/"projects"/n/"contract.lock") for n in names}) == 1, "contract mismatch")
    if args.full:
        run("tests/timing.py")
        for key, command in [("thresholds", ["tests/thresholds.py"]), ("mutations", ["tests/mutations.py"]), ("stress", ["tests/stress.py"]),
                             ("differential", ["-m", "tests.cases"])]:
            observed = json.loads(run(*command, capture=True))
            require(observed == json.loads((ROOT/"evidence"/(key+".json")).read_text()), key+" evidence differs")
            print(key + " reproduced", flush=True)
    check_pin()
    print(f"Pass | {len(JOBS)} units | frozen authority {PIN[:12]}")


if __name__ == "__main__":
    main()
