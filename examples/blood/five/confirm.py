"""Confirm one proven five-byte loop against the preceding production CLI."""
import argparse
import hashlib
import json
import os
import platform
import random
import secrets
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
BLOOD = HERE.parent
BUILD = BLOOD / "build"
sys.dont_write_bytecode = True
sys.path.insert(0, str(BLOOD.parents[1] / "toolchain"))
from check_promotion import check_snapshot
from optimize import BASE, ROOT, check, decide, digest, save, score, validate

PREVIOUS = "d42712bb3f909c95ac87e6dc0b2c462643b19bb1"
TASKS = ["sparse", "frequent", "collisions"]
TOOLS = ["before", "after"]
PAIRS = 12
ARGS = ["--strict-fast", "-j1", "-c", "ERROR"]
FLAGS = ["-std=c17", "-O3", "-D_DARWIN_C_SOURCE", "-Wall", "-Wextra", "-Werror",
         "-Ibuild/verified", "-Ibuild/verified/source", "-pthread"]


def selected(directory, local):
    path = directory / "run.json"
    run = json.loads(path.read_text())
    check((directory / "run.sha256").read_text().split() == [digest(path), path.name]
          and json.loads((directory / "freeze.json").read_text()) == run["frozen"],
          "changed kernel record")
    result = decide(run)
    check(result == run["result"] and result["challenger"] and
          run["target"] == "apple-silicon", "incomplete kernel experiment")
    name = result["challenger"] if result["decision"] == "PROMOTE" else BASE
    check_snapshot(HERE / "optimize.json", run, name)
    if local:
        for c in run["order"]:
            validate(run, directory, c)
        check(run["verifier"] == digest(ROOT / "build/clean"), "changed verifier")
        for file, sha in run["attempts"][name]["snapshot"].items():
            if file not in ("test.c", "bench.h", "inputs.sha256"):
                check(digest(BUILD / "verified/source" / file) == sha,
                      "mismatched CLI input " + file)
    return dict(kernel=digest(path), selected=name, script=digest(Path(__file__)),
                previous=PREVIOUS, args=ARGS, flags=FLAGS, tasks=TASKS, pairs=PAIRS)


def build(out):
    verified = BUILD / "verified"
    src = verified / "source"
    for ledger in ("checkout.sha256", "source/inputs.sha256"):
        cwd = BLOOD if ledger == "checkout.sha256" else src
        subprocess.run(["sha256sum", "--quiet", "-c", verified / ledger], cwd=cwd, check=True)

    def at_previous(path):
        return subprocess.check_output(["git", "show", PREVIOUS + ":examples/blood/" + path],
                                       cwd=BLOOD)

    for path in ("bytevec.h", "tree.h", "short_scalar.h", "short_neon.h", "search.c"):
        check(at_previous(path) == (src / path).read_bytes(), "changed shared input " + path)
    check((src / "g3.c").read_bytes() == b'#define CGREP_PLAN 3\n#include "cgrep.c"\n',
          "unexpected build plan")
    (out / "cgrep.c").write_bytes(at_previous("cgrep.c"))
    shutil.copyfile(src / "g3.c", out / "g3.c")
    for tool, folder in zip(TOOLS, [out, src]):
        # Darwin embeds the output name in the signature. Use tune/build.sh's basename.
        subprocess.run(["clang", *FLAGS, folder / "g3.c", "-o", out / "tool"],
                       check=True, cwd=BLOOD)
        (out / "tool").rename(out / tool)
    check(digest(out / "after") == digest(BUILD / "cgrep"), "CLI differs from verified build")
    return dict(compiler=subprocess.check_output(["clang", "--version"], text=True).splitlines()[0],
                host=platform.platform(), ledger=digest(src / "inputs.sha256"),
                receipt=digest(verified / "verified"), generated=digest(verified / "Search/checked.c"),
                source=dict(before=digest(out / "cgrep.c"), after=digest(src / "cgrep.c")),
                binaries={c: digest(out / c) for c in TOOLS})


def corpus(task, seed):
    # Vary line lengths, alignment and the final LF. Each pair gets a fresh file.
    rng = random.Random(seed)
    rows = []
    for i in range(256):
        hit = i % (2 if task == "frequent" else 32) == 0
        level = "ERROR" if hit else ("EQQQR" if task == "collisions" else "INFO")
        row = f"ts={rng.getrandbits(40)} svc-{i%16:02d} {level} ms={rng.randrange(1000)} "
        rows.append(row.encode() + b"detail=" + b"x"*rng.randrange(24, 112) + b"\n")
    return b"".join(rng.choices(rows, k=262144)) + b"ERROR" + rng.choice([b"", b"\n"])


def decision(rows):
    ns = score(rows, TOOLS, TASKS, PAIRS)
    check(len({r["sha256"] for r in rows}) == len(rows), "reused file")
    for task in TASKS:
        sequence = [r["order"] for r in rows if r["task"] == task]
        check(all(a == b[::-1] for a, b in zip(sequence, sequence[1:])), "order did not alternate")
    for row in rows:
        check(row["count"] > 0 and row["outputs"] == {c: row["count"] for c in TOOLS},
              "missing output parity")
    wins = sum(r["ns"]["after"] < r["ns"]["before"] for r in rows)
    ratios = {t: ns["before"][t] / ns["after"][t] for t in TASKS}
    speed = sum(ns["before"].values()) / sum(ns["after"].values())
    promote = min(ratios.values()) >= 1 and speed >= 1.02 and wins >= .70 * len(rows)
    return dict(decision="PROMOTE" if promote else "KEEP", wins=wins,
                speedup=speed, ratios=ratios, medians_ns=ns)


def measure(directory):
    check((platform.system(), platform.machine()) == ("Darwin", "arm64"), "requires Apple Silicon")
    out = Path(tempfile.mkdtemp(prefix="five-confirm.", dir=ROOT / "build"))
    print(out, flush=True)
    frozen = selected(directory, True)
    frozen.update(build(out))
    rg = shutil.which("rg")
    check(rg, "missing ripgrep")
    frozen["rg"] = digest(Path(rg))
    save(out / "cli-freeze.json", frozen)
    record = dict(freeze=digest(out / "cli-freeze.json"), rows=[],
                  result=dict(decision="KEEP", incomplete=True))
    log = out / "cli.json"
    save(log, record)
    os.environ.pop("RIPGREP_CONFIG_PATH", None)
    os.environ["LC_ALL"] = "C"
    orders = {t: secrets.randbelow(2) for t in TASKS}
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        path = Path(tmp) / "input"
        for i in range(PAIRS):
            tasks = TASKS.copy()
            random.SystemRandom().shuffle(tasks)
            for task in tasks:
                seed = secrets.randbits(64)
                path.write_bytes(corpus(task, seed))
                sha = digest(path)
                expected = subprocess.check_output([rg, *ARGS[1:], path])
                order = TOOLS if (orders[task]+i) % 2 else TOOLS[::-1]
                ns, outputs = {}, {}
                for c in order:
                    check(digest(out / c) == frozen["binaries"][c], "changed executable")
                    cmd = [out / c, *ARGS, path]
                    start = time.perf_counter_ns()
                    got = subprocess.check_output(cmd)
                    ns[c] = time.perf_counter_ns() - start
                    check(got == expected, "output differs from rg")
                    outputs[c] = int(got)
                check(digest(path) == sha, "input changed")
                record["rows"].append(dict(task=task, seed=seed, sha256=sha, count=int(expected),
                                           order=order, outputs=outputs, ns=ns))
                save(log, record)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        again = selected(directory, True)
        again.update(build(Path(tmp)), rg=digest(Path(rg)))
        check(again == frozen and record["freeze"] == digest(out / "cli-freeze.json")
              and all(digest(out / c) == frozen["binaries"][c] for c in TOOLS), "inputs changed")
    record["result"] = decision(record["rows"])
    save(log, record)
    return record["result"]


def report(directory):
    record = json.loads((directory / "cli.json").read_text())
    path = directory / "cli-freeze.json"
    frozen = json.loads(path.read_text())
    check(record["freeze"] == digest(path) and
          all(frozen[k] == v for k, v in selected(directory, False).items()), "changed freeze")
    result = decision(record["rows"])
    check(result == record["result"], "incorrect CLI decision")
    if result["decision"] == "PROMOTE":
        check(frozen["source"]["after"] == digest(BLOOD / "cgrep.c"), "changed CLI source")
    for r in record["rows"]:
        data = corpus(r["task"], r["seed"])
        check(hashlib.sha256(data).hexdigest() == r["sha256"] and
              data.count(b"ERROR") == r["count"], "changed holdout")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--kernel", type=Path, help="local optimizer directory")
    group.add_argument("--report", type=Path, help="archive with kernel and CLI results")
    args = parser.parse_args()
    result = report(args.report) if args.report else measure(args.kernel)
    print(json.dumps(result, indent=2))
