"""Rebuild just the frozen adaptive finalist in a private cgrep checkout."""
import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BLOOD = HERE.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(BLOOD.parents[1] / "toolchain"))
from optimize import ROOT, check, decide, digest, validate
from check_promotion import check_snapshot

PREVIOUS = "7f595fd350d33bfb000e321af3437673d93af9cf"
ARCHIVE = HERE / "results/apple"


def finalist(directory, local):
    path = directory / "run.json"
    run = json.loads(path.read_text())
    check((directory / "run.sha256").read_text().split() == [digest(path), "run.json"] and
          json.loads((directory / "freeze.json").read_text()) == run["frozen"],
          "changed kernel evidence")
    check(run["policy"] == json.loads((HERE / "optimize.json").read_text()) and
          run["target"] == "apple-silicon", "unexpected project")
    result = decide(run)
    check(run["result"] == result and result["challenger"], "missing verified finalist")
    if local:
        for name in run["order"]:
            validate(run, directory, name)
    else:
        headers = run["policy"]["targets"]["apple-silicon"]["proposals"]
        check(run["proposal_files"] == headers, "different archived candidates")
        check(len(run["order"]) == len(headers)+1, "incomplete archive")
        for name, header in zip(run["order"], ["adaptive.h", *headers]):
            check(run["attempts"][name]["inputs"]["adaptive.h"] == digest(HERE / header),
                  "changed candidate " + header)
    return run, result["challenger"]


def prepare(root, directory, local):
    run, name = finalist(directory, local)
    d = root / "examples/blood"
    (root / "toolchain").symlink_to(ROOT / "toolchain")
    (d / "tune").mkdir(parents=True)
    for pattern in ("*.lean", "*.clean", "*.c", "*.h", "Makefile", "verify.sh",
                    "tune/build.sh", "tune/defaults", "adaptive/optimize.json",
                    "adaptive/test.c", "adaptive/stage.py", "adaptive/process.py",
                    "adaptive/dispatch.patch", "adaptive/*.h",
                    "five/confirm.py", "five/*.h"):
        for src in BLOOD.glob(pattern):
            dst = d / src.relative_to(BLOOD)
            dst.parent.mkdir(exist_ok=True)
            shutil.copyfile(src, dst)
    target = d / "adaptive/adaptive.h"
    if local:
        source = directory / name / "proof/source"
        shutil.copyfile(source / "adaptive.h", target)
        for proof in run["policy"]["proofs"]:
            shutil.copyfile(source / proof, d / proof)
    else:
        shutil.copyfile(HERE / run["proposal_files"][run["order"].index(name)-1], target)
    check_snapshot(d / "adaptive/optimize.json", run, name)
    subprocess.run(["patch", "-s", "-F", "0", d / "cgrep.c"], check=True,
                   input=(HERE / "dispatch.patch").read_bytes())
    return d, run, name


def check_cli(d, run, name):
    snapshot = d / "build/verified/source"
    for file, sha in run["attempts"][name]["snapshot"].items():
        if file not in ("test.c", "bench.h", "inputs.sha256"):
            check(digest(snapshot / file) == sha, "different CLI input " + file)
    check(digest(snapshot / "cgrep.c") == digest(d / "cgrep.c"), "different dispatch")
    check((snapshot.parent / "verified").is_file(), "missing CLI receipt")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--kernel", type=Path, help="local optimizer output, default is archived finalist")
    args = p.parse_args()
    clean = Path(os.environ.get("CLEAN", ROOT / "build/clean")).resolve()
    root = Path(tempfile.mkdtemp(prefix="adaptive-cli.", dir=ROOT / "build"))
    d, run, name = prepare(root, args.kernel or ARCHIVE, bool(args.kernel))
    if args.kernel:
        check(digest(clean) == run["verifier"], "rebuild with the same verifier")
    subprocess.run(["make", "ADAPTIVE_TRIAL=1", "HOST_CC=clang", "CLEAN="+str(clean),
                    "build/cgrep"], cwd=d, check=True)
    check_cli(d, run, name)
    print("Trial CLI in", d / "build/cgrep")


if __name__ == "__main__":
    main()
