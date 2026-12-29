"""Build both verified cgrep programs privately, confirm once and replay the vote."""
import argparse
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
import guard
from diagnose import BLOOD, HERE
from check_promotion import check_snapshot
from optimize import BASE, ROOT, check, decide, digest, files, validate

ARCHIVE = HERE / "results/apple"
PRIOR = BLOOD / "compact/results/apple/cli-freeze.json"
PATTERNS = ("*.lean", "*.clean", "*.c", "*.h", "Makefile", "verify.sh", "tune/build.sh",
            "tune/defaults", "five/*.h", "adaptive/router.h", "compact/first_reverse.h",
            "layout/Packed*.lean", "layout/test.c", "layout/optimize.json", "layout/packed.h")


def read(path):
    return json.loads(path.read_text())


def selected(kernel, local):
    path = kernel / "run.json"
    run = read(path)
    check((kernel / "run.sha256").read_text().split() == [digest(path), "run.json"] and
          read(kernel / "freeze.json") == run["frozen"], "changed kernel evidence")
    check(run["policy"] == read(HERE / "optimize.json") and run["target"] == "apple-silicon",
          "different policy or target")
    result = decide(run)
    check(result == run["result"] and result["challenger"], "no verified challenger")
    if local:
        for name in run["order"]:
            validate(run, kernel, name)
        check(run["verifier"] == digest(ROOT / "build/clean"), "changed verifier")
    else:
        proposals = run["policy"]["targets"][run["target"]]["proposals"]
        check(run["proposal_files"] == proposals and len(run["order"]) == 1 + len(proposals),
              "unexpected archived candidate")
    check_snapshot(HERE / "optimize.json", run, BASE)
    return run, result["challenger"]


def home(root, role):
    return root / role / "examples/blood"


def prepare(root, kernel, local):
    run, name = selected(kernel, local)
    sources = {}
    for role in guard.TOOLS:
        d = home(root, role)
        d.mkdir(parents=True)
        (root / role / "toolchain").symlink_to(ROOT / "toolchain")
        for pattern in PATTERNS:
            for src in BLOOD.glob(pattern):
                dest = d / src.relative_to(BLOOD)
                dest.parent.mkdir(exist_ok=True)
                shutil.copyfile(src, dest)
        cli = d / "cgrep.c"
        installed = b'#include "packed.h"' in cli.read_bytes()
        if (role == "after") != installed:
            direction = ["-R"] if installed else []
            subprocess.run(["patch", "-s", "-F", "0", *direction, cli], check=True,
                           input=(HERE / "dispatch.patch").read_bytes())
        sources[role] = digest(cli)
        if role == "after":
            if local:
                for file in ("packed.h", *run["policy"]["proofs"]):
                    shutil.copyfile(kernel / name / "proof/source" / file, d / "layout" / file)
            else:
                proposal = run["proposal_files"][run["order"].index(name)-1]
                shutil.copyfile(HERE / proposal, d / "layout/packed.h")
            check_snapshot(d / "layout/optimize.json", run, name)
    check(sources["before"] == read(PRIOR)["source"]["after"], "wrong control source")
    return dict(kernel=digest(kernel / "run.json"), kernel_vote=run["result"]["decision"],
                finalist=name, source=sources, script=digest(Path(__file__)), recipe="3-o3",
                builder=digest(BLOOD / "tune/build.sh"), patch=digest(HERE / "dispatch.patch"),
                compiler=run["compiler"], host=run["host"]), run


def check_build(d, role, run, frozen):
    verified = d / "build/verified"
    src = verified / "source"
    for ledger, cwd in ((verified / "checkout.sha256", d), (src / "inputs.sha256", src)):
        subprocess.run(["sha256sum", "--quiet", "-c", ledger], cwd=cwd, check=True)
    check(digest(src / "cgrep.c") == frozen["source"][role], "changed dispatch")
    check((src / "g3.c").read_bytes() == b'#define CGREP_PLAN 3\n#include "cgrep.c"\n',
          "unexpected plan")
    check(digest(d / "tune/build.sh") == frozen["builder"], "changed builder")
    if role == "before":
        check(digest(src / "inputs.sha256") == read(PRIOR)["ledgers"]["after"],
              "wrong control capture")
    else:
        for file, sha in run["attempts"][frozen["finalist"]]["snapshot"].items():
            # first_reverse.h is present as adaptive.h in both captures.
            if file not in ("inputs.sha256", "test.c", "bench.h", "first_reverse.h"):
                check(digest(src / file) == sha, "changed CLI input " + file)
    return digest(src / "inputs.sha256"), digest(verified / "verified")


def build(kernel):
    root = Path(tempfile.mkdtemp(prefix="paired-cli.", dir=ROOT / "build"))
    print(root, flush=True)
    info, run = prepare(root, kernel, kernel != ARCHIVE)
    for role in guard.TOOLS:
        d = home(root, role)
        subprocess.run(["make", "PACKED_TRIAL=" + str(int(role == "after")), "HOST_CC=clang",
                        "CLEAN=" + str(ROOT / "build/clean"), "build/cgrep"], cwd=d, check=True)
        check_build(d, role, run, info)
    return root


def rebuild(dest, kernel, root):
    with tempfile.TemporaryDirectory() as tmp:
        expected = Path(tmp)
        frozen, run = prepare(expected, kernel, True)
        version = subprocess.check_output(["clang", "--version"], text=True).splitlines()[0]
        check(platform.platform() == frozen["host"] and version == frozen["compiler"],
              "changed machine or compiler")
        frozen.update(binaries={}, ledgers={}, receipts={}, generated={})
        for role in guard.TOOLS:
            d, wanted = home(root, role), home(expected, role)
            for pattern in PATTERNS:
                for src in wanted.glob(pattern):
                    check(digest(src) == digest(d / src.relative_to(wanted)),
                          "different staged source " + src.name)
            ledger, receipt = check_build(d, role, run, frozen)
            frozen["ledgers"][role] = ledger
            frozen["receipts"][role] = receipt
            frozen["generated"][role] = digest(d / "build/verified/Search/checked.c")
            if role == "before":
                shared = files(d / "build/verified/source")
            else:
                actual = files(d / "build/verified/source")
                for key in ("cgrep.c", "inputs.sha256"):
                    shared.pop(key)
                    actual.pop(key)
                for key in ("packed.h", "PackedSource.lean", "PackedProof.lean",
                            "PackedAgent.lean", "PackedImports.lean"):
                    actual.pop(key)
                check(shared == actual and len(set(frozen["generated"].values())) == 1,
                      "unrelated change to CLI inputs")
            subprocess.run(["sh", "tune/build.sh", "cgrep", frozen["recipe"], dest / role],
                           cwd=d, check=True, env=dict(os.environ, HOST_CC="clang"))
            frozen["binaries"][role] = digest(dest / role)
            check(digest(d / "build/cgrep") == digest(dest / role), "changed executable")
    return frozen


def replay(folder):
    with tempfile.TemporaryDirectory() as tmp:
        expected, _ = prepare(Path(tmp), folder, False)
    path = folder / "cli-freeze.json"
    frozen = read(path)
    record = read(folder / "cli.json")
    expected.update(guard.policy(), primary=guard.SHORT)
    check(record["freeze"] == digest(path) and all(frozen[k] == v for k, v in expected.items()),
          "changed process freeze")
    result = guard.vote(record["rows"], frozen["kernel_vote"], guard.SHORT)
    check(result == record["result"], "incorrect decision")
    guard.replay_inputs(record["rows"])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    for name in ("build", "confirm", "replay"):
        cmd = actions.add_parser(name)
        cmd.add_argument("kernel", type=Path, nargs=None if name == "confirm" else "?",
                         default=ARCHIVE)
        if name == "confirm":
            cmd.add_argument("pair", type=Path)
    args = parser.parse_args()
    kernel = args.kernel.resolve()
    if args.action == "build":
        print("CLI pair in", build(kernel))
        return
    if args.action == "confirm":
        out = Path(tempfile.mkdtemp(prefix="paired-vote.", dir=ROOT / "build"))
        print(out, flush=True)
        result = guard.measure(out, lambda d: rebuild(d, kernel, args.pair.resolve()), guard.SHORT)
    else:
        result = replay(kernel)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
