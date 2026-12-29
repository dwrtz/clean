"""Run the frozen adaptive protocol with the pre-dispatch CLI in its before slot."""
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "confirm", "replay", "blood"))
    parser.add_argument("--previous", action="store_true", help="use the original adaptive project")
    parser.add_argument("--kernel", type=Path, help="optimizer directory")
    parser.add_argument("--cli", type=Path, help="verified trial executable")
    args = parser.parse_args()
    if args.action == "confirm" and not (args.kernel and args.cli):
        parser.error("confirmation requires --kernel and --cli")
    if args.action == "blood" and not args.cli:
        parser.error("Blood comparison requires --cli")
    if (args.action not in ("blood", "confirm") and args.cli) or (
            args.action not in ("build", "confirm") and args.kernel):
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
        elif args.action in ("confirm", "blood"):
            run("make", "PRIOR_CLI=1", "build/cgrep")
            if args.action == "blood":
                subprocess.run(["sh", "adaptive/blood.sh", args.cli.resolve(), d / "build/cgrep"],
                               cwd=BLOOD, check=True, env=env)
            else:
                run(python, "adaptive/process.py", "--kernel", args.kernel.resolve(),
                    "--cli", args.cli.resolve())
        else:
            if args.previous:
                run(python, "adaptive/test_process.py")
            run(python, "adaptive/process.py", "--report", "adaptive/results/apple")


if __name__ == "__main__":
    main()
