"""Rebuild the pre-dispatch control. Protect the short scanner on new comparisons."""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BLOOD = HERE.parent
ROOT = BLOOD.parents[1]


def workspace(root, previous):
    """Reconstruct the original checkout layout for stage.py and process.py.

    Both scripts are part of the historical evidence. A prior report must
    replay even after the trial dispatch has become the production source.
    """
    (root / "toolchain").symlink_to(ROOT / "toolchain")
    d = root / "examples/blood"
    for pattern in ("*.lean", "*.clean", "*.c", "*.h", "Makefile", "verify.sh",
                    "tune/build.sh", "tune/defaults", "five/confirm.py", "five/*.h",
                    "adaptive/*.py", "adaptive/*.h", "adaptive/test.c", "adaptive/dispatch.patch"):
        for src in BLOOD.glob(pattern):
            dst = d / src.relative_to(BLOOD)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dst)
    project = BLOOD / "adaptive" if previous else HERE
    config = project / "optimize.json"
    shutil.copyfile(config, d / "adaptive/optimize.json")
    for name in json.loads(config.read_text())["targets"]["apple-silicon"]["proposals"]:
        shutil.copyfile(project / name, d / "adaptive" / name)
    (d / "adaptive/results").symlink_to(project / "results")
    (d / "five/results").symlink_to(BLOOD / "five/results")
    source = d / "cgrep.c"
    if b'#include "router.h"' in source.read_bytes():
        subprocess.run(["patch", "-s", "-R", "-F", "0", source], check=True,
                       input=(d / "adaptive/dispatch.patch").read_bytes())
    before = json.loads((BLOOD / "adaptive/results/apple/cli-freeze.json").read_text())
    if hashlib.sha256(source.read_bytes()).hexdigest() != before["source"]["before"]:
        raise ValueError("changed pre-dispatch CLI")
    return d


def guarded(directory, kernel, cli, evidence):
    # Import the archived build protocol from the reconstructed checkout.
    # Leave its old three-task votes and their replay unchanged.
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(directory / "adaptive"), str(BLOOD / "layout")]
    import process
    import guard
    from optimize import check, digest

    def common(old):
        # guard supplies the oracle identity and seven-task schedule.
        new = {k: v for k, v in old.items() if k not in ("pairs", "tasks", "args", "rg")}
        return dict(new, adapter=digest(Path(__file__)))

    if evidence:
        expected, _ = process.policy(kernel, True)
        required = dict(common(expected), **guard.policy(), primary=guard.FIVE,
                        builder=digest(directory / "tune/build.sh"))
        frozen = evidence / "cli-freeze.json"
        meta = json.loads(frozen.read_text())
        record = json.loads((evidence / "cli.json").read_text())
        check(record["freeze"] == digest(frozen) and
              all(meta[k] == v for k, v in required.items()), "changed process inputs")
        actual = guard.vote(record["rows"], meta["kernel_vote"], guard.FIVE)
        check(record["result"] == actual, "incorrect decision")
        guard.replay_inputs(record["rows"])
        return actual

    check(cli.name == "cgrep" and cli.parent.name == "build", "pass the trial executable")
    rg = shutil.which("rg")
    check(rg, "missing ripgrep")
    out = Path(tempfile.mkdtemp(prefix="guarded-five.", dir=ROOT / "build"))
    print(out, flush=True)

    def rebuild(dest):
        return common(process.rebuild(dest, kernel, cli.parents[1], Path(rg).resolve()))

    return guard.measure(out, rebuild, guard.FIVE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "confirm", "replay", "blood"))
    parser.add_argument("--previous", action="store_true", help="use the original adaptive project")
    parser.add_argument("--kernel", type=Path, help="optimizer directory")
    parser.add_argument("--cli", type=Path, help="verified trial executable")
    parser.add_argument("--evidence", type=Path, help="replay a new seven-task process vote")
    args = parser.parse_args()
    if args.action == "confirm" and not (args.kernel and args.cli):
        parser.error("confirmation requires --kernel and --cli")
    if args.action == "blood" and not args.cli:
        parser.error("Blood comparison requires --cli")
    if args.evidence and (args.action != "replay" or not args.kernel):
        parser.error("use replay --kernel RUN --evidence VOTE")
    if (args.action not in ("blood", "confirm") and args.cli) or (
            args.action not in ("build", "confirm") and args.kernel and not args.evidence):
        parser.error("unexpected evidence path")
    env = dict(os.environ, CLEAN=str(Path(os.environ.get("CLEAN", ROOT / "build/clean")).resolve()),
               COMPACT_TRIAL="0" if args.previous else "1", HOST_CC="clang")
    (BLOOD / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=BLOOD / "build") as tmp:
        d = workspace(Path(tmp), args.previous)

        def run(*cmd):
            subprocess.run(cmd, cwd=d, check=True, env=env)

        python = sys.executable
        if args.action == "build":
            extra = ["--kernel", args.kernel.resolve()] if args.kernel else []
            run(python, "adaptive/stage.py", *extra)
        elif args.evidence:
            print(json.dumps(guarded(d, args.kernel.resolve(), None, args.evidence), indent=2))
        elif args.action in ("confirm", "blood"):
            run("make", "PRIOR_CLI=1", "build/cgrep")
            if args.action == "blood":
                subprocess.run(["sh", "adaptive/blood.sh", args.cli.resolve(), d / "build/cgrep"],
                               cwd=BLOOD, check=True, env=env)
            else:
                print(json.dumps(guarded(d, args.kernel.resolve(), args.cli.resolve(), None), indent=2))
        else:
            if args.previous:
                run(python, "adaptive/test_process.py")
            run(python, "adaptive/process.py", "--report", "adaptive/results/apple")


if __name__ == "__main__":
    main()
