"""Screen the two scheduling alternatives against the unmodified Apple executable."""
import hashlib
import json
import os
import platform
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from trees import generate, inspect, SCREEN_SEED

HERE = Path(__file__).resolve().parent
BLOOD = HERE.parents[2]
ROOT = BLOOD.parents[1]
BUILD = BLOOD / "build"
SRC = BUILD / "verified/source"
NAMES = ["directories", "shared"]
PRIOR = BLOOD / "compact/results/apple/cli-freeze.json"
FLAGS = ["-std=c17", "-O3", "-D_DARWIN_C_SOURCE", "-Wall", "-Wextra", "-Werror"]


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def run(cwd, *cmd, **kw):
    env = dict(os.environ, LC_ALL="C", HOST_CC="clang")
    env.pop("RIPGREP_CONFIG_PATH", None)
    return subprocess.run(cmd, cwd=cwd, env=env, check=True, text=True, timeout=300, **kw)


def proposal(directory, name):
    target = directory / "tree.h"
    run(directory, "patch", "-s", "-F", "0", "-i", HERE / "queue.patch", "tree.h")
    if name == "directories":
        # Disable regular-file sharing alone. Directory publication, waiting
        # and the bounded depth-first fallback stay identical.
        text = target.read_text()
        old = "if (w && p->pool && tree_share"
        check(text.count(old) == 1, "unexpected sharing site")
        target.write_text(text.replace(old, "if (type==DT_DIR && w && p->pool && tree_share"))
    else:
        check(name == "shared", "unknown scheduler")


def inputs():
    paths = [HERE / f for f in ("queue.patch", "screen.py", "trees.py")]
    paths += [BLOOD / f for f in ("tree.h", "cgrep.c", "tune/build.sh", "tune/defaults",
                                  "tune/loop.c", "tune/workloads.h", "lab/command.h", "policy.c")]
    return {str(p.relative_to(BLOOD)): digest(p) for p in paths}


def production():
    check(platform.system() == "Darwin" and platform.machine() == "arm64", "requires Apple Silicon")
    expected = json.loads(PRIOR.read_text())
    run(SRC, "sha256sum", "--quiet", "-c", "inputs.sha256")
    run(BLOOD, "sha256sum", "--quiet", "-c", "build/verified/checkout.sha256")
    check(digest(SRC / "inputs.sha256") == expected["ledgers"]["after"] and
          digest(BUILD / "verified/verified") == expected["receipts"]["after"],
          "unexpected production snapshot")
    check(digest(SRC / "tree.h") == digest(BLOOD / "tree.h"), "changed tree.h")
    return dict(compiler=subprocess.check_output(["clang", "--version"], text=True).splitlines()[0],
                target=platform.platform(), flags=FLAGS + ["-Ibuild/verified", "-pthread"],
                recipe="3-o3", ledger=digest(SRC / "inputs.sha256"),
                receipt=digest(BUILD / "verified/verified"),
                verifier=digest(ROOT / "build/clean"), generator=inputs(),
                reference=digest(Path(shutil.which("rg"))))


def compile_tool(out, name):
    d = out / ("src-" + name)
    src = d / "build/verified/source"
    shutil.copytree(SRC, src)
    shutil.copytree(SRC.parent / "Search", src.parent / "Search")
    if name != "stock":
        proposal(src, name)
    run(d, "sh", BLOOD / "tune/build.sh", "cgrep", "3-o3", out / name)
    if name == "stock":
        check(digest(out / name) == digest(BUILD / "cgrep"), "production rebuild differs")
    return dict(source=digest(src / "tree.h"), binary=digest(out / name))


def score(driver, phase, csv):
    with csv.open() as f:
        row = run(driver.parent, driver, "judge", "queue", phase,
                  stdin=f, stdout=subprocess.PIPE).stdout.split()
    return dict(wall=float(row[0]), cpu=float(row[1]), worst=float(row[2]),
                wins=int(row[3]), decision=row[4])


def sample(out, phase, name, d):
    path = out / (name + ".csv")
    with path.open("x") as f:
        run(d, out / "runner", "sample", "queue", phase, "oracle",
            out / "stock", out / name, stdout=f)
    return score(out / "runner", phase, path)


def oracle(out, d, phase):
    (d / "oracle").mkdir()
    run(d, out / "runner", "oracle", "queue", phase, shutil.which("rg"), "oracle")
    return {p.name: digest(p) for p in (d / "oracle").glob("*.stdout")}


def main():
    info = production()
    out = Path(tempfile.mkdtemp(prefix="workers.", dir=BUILD))
    print(out, flush=True)
    run(BLOOD, "clang", *FLAGS, "-Ibuild/verified", "tune/loop.c", "-lm", "-o", out / "runner")
    info["runner"] = digest(out / "runner")
    info["binaries"] = {n: compile_tool(out, n) for n in ["stock", *NAMES]}
    d = out / "screen"
    d.mkdir()
    run(BLOOD, "cp", "-cR", BUILD / "corpus/compiler", d / "compiler")
    info["trees"] = {t: generate(t, SCREEN_SEED, d / t) for t in ("flat", "skew")}
    info["trees"]["compiler"] = inspect(d / "compiler")
    info["oracles"] = oracle(out, d, "screen")
    order = NAMES.copy()
    random.SystemRandom().shuffle(order)
    info["order"] = order
    save(out / "screen-freeze.json", info)
    results = {}
    for name in order:
        results[name] = sample(out, "screen", name, d)
        print(name, results[name], flush=True)
    check(all(inspect(d / t) == data for t, data in info["trees"].items()), "changed trees")
    check(all(digest(out / n) == item["binary"] for n, item in info["binaries"].items()),
          "changed screen binary")
    winner = max(NAMES, key=lambda n: results[n]["wall"])
    save(out / "screen.json", dict(freeze=digest(out / "screen-freeze.json"),
                                   scores=results, selected=winner))
    print("Selected", winner)


if __name__ == "__main__":
    main()
