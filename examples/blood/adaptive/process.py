"""Measure one frozen CLI. Each of the two independent votes can veto promotion."""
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

sys.dont_write_bytecode = True
from stage import BLOOD, HERE, PREVIOUS, ROOT, check, check_cli, digest, prepare
from optimize import save
sys.path.insert(0, str(BLOOD / "five"))
from confirm import ARGS, TASKS, PAIRS, TOOLS, corpus, decision


def policy(directory, local):
    with tempfile.TemporaryDirectory() as tmp:
        d, run, name = prepare(Path(tmp), directory, local)
        challenger = digest(d / "cgrep.c")
    return dict(kernel=digest(directory / "run.json"), finalist=name,
                kernel_vote=run["result"]["decision"], previous=PREVIOUS,
                source=dict(before=digest(BLOOD / "cgrep.c"), after=challenger),
                script=digest(HERE / "process.py"), stage=digest(HERE / "stage.py"),
                protocol=digest(BLOOD / "five/confirm.py"), args=ARGS,
                tasks=TASKS, pairs=PAIRS), run


def rebuild(out, kernel, trial, rg):
    frozen, run = policy(kernel, True)
    check(run["verifier"] == digest(ROOT / "build/clean"), "verifier changed")
    check_cli(trial, run, frozen["finalist"])
    for file in ("verify.sh", "adaptive.clean", "five.clean", "short.clean", "project.clean"):
        check(digest(BLOOD / file) == digest(trial / file), "changed recipe " + file)
    for name in ("cgrep.c", "short_neon.h", "short_scalar.h", "bytevec.h", "tree.h",
                 "search.c", "tune/build.sh", "tune/defaults"):
        old = subprocess.check_output(["git", "show", PREVIOUS + ":examples/blood/" + name],
                                      cwd=BLOOD)
        check(old == (BLOOD / name).read_bytes(), "changed production " + name)
        if name != "cgrep.c":
            check(old == (trial / name).read_bytes(), "different trial dependency " + name)
    frozen.update(compiler=subprocess.check_output(["clang", "--version"], text=True).splitlines()[0],
                  host=platform.platform(), recipe="3-o3", rg=digest(rg),
                  builder=digest(BLOOD / "tune/build.sh"), binaries={}, ledgers={}, receipts={})
    for c, home in zip(TOOLS, (BLOOD, trial)):
        verified = home / "build/verified"
        src = verified / "source"
        for ledger, cwd in ((verified / "checkout.sha256", home), (src / "inputs.sha256", src)):
            subprocess.run(["sha256sum", "--quiet", "-c", ledger], cwd=cwd, check=True)
        check(digest(src / "cgrep.c") == frozen["source"][c], "unexpected CLI source")
        check((src / "g3.c").read_bytes() == b'#define CGREP_PLAN 3\n#include "cgrep.c"\n',
              "unexpected plan")
        frozen["ledgers"][c] = digest(src / "inputs.sha256")
        frozen["receipts"][c] = digest(verified / "verified")
        subprocess.run(["sh", "tune/build.sh", "cgrep", "3-o3", out / c],
                       env=dict(os.environ, HOST_CC="clang"), cwd=home, check=True)
        frozen["binaries"][c] = digest(out / c)
        check(digest(home / "build/cgrep") == digest(out / c), "different rebuilt binary")
    return frozen


def result(rows, kernel_vote):
    vote = decision(rows)
    promote = vote["decision"] == kernel_vote == "PROMOTE"
    return dict(kernel=kernel_vote, cli=vote, decision="PROMOTE" if promote else "KEEP")


def measure(kernel, cli):
    check((platform.system(), platform.machine()) == ("Darwin", "arm64"), "requires Apple Silicon")
    check(cli.name == "cgrep" and cli.parent.name == "build", "pass the trial executable")
    trial = cli.resolve().parents[1]
    out = Path(tempfile.mkdtemp(prefix="adaptive-process.", dir=ROOT / "build"))
    print(out, flush=True)
    oracle = shutil.which("rg")
    check(oracle, "missing ripgrep")
    rg = Path(oracle).resolve()
    os.environ.pop("RIPGREP_CONFIG_PATH", None)
    os.environ["LC_ALL"] = "C"
    frozen = rebuild(out, kernel, trial, rg)
    freeze = out / "cli-freeze.json"
    save(freeze, frozen)
    log = out / "cli.json"
    record = dict(freeze=digest(freeze), rows=[], result=dict(decision="KEEP", incomplete=True))
    save(log, record)
    starts = {t: secrets.randbelow(2) for t in TASKS}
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
                order = TOOLS if (starts[task]+i) % 2 else TOOLS[::-1]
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
        check(frozen == rebuild(Path(tmp), kernel, trial, rg) and
              digest(freeze) == record["freeze"] and
              all(digest(out / c) == frozen["binaries"][c] for c in TOOLS), "inputs changed")
    record["result"] = result(record["rows"], frozen["kernel_vote"])
    save(log, record)
    return record["result"]


def report(directory):
    record = json.loads((directory / "cli.json").read_text())
    path = directory / "cli-freeze.json"
    frozen = json.loads(path.read_text())
    expected, _ = policy(directory, False)
    check(record["freeze"] == digest(path) and all(frozen[k] == v for k,v in expected.items())
          and frozen["builder"] == digest(BLOOD / "tune/build.sh"), "changed CLI inputs")
    actual = result(record["rows"], expected["kernel_vote"])
    check(record["result"] == actual, "incorrect decision")
    for row in record["rows"]:
        data = corpus(row["task"], row["seed"])
        check(hashlib.sha256(data).hexdigest() == row["sha256"] and
              data.count(b"ERROR") == row["count"], "changed holdout")
    return actual


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--kernel", type=Path)
    group.add_argument("--report", type=Path)
    parser.add_argument("--cli", type=Path)
    args = parser.parse_args()
    if bool(args.kernel) != bool(args.cli):
        parser.error("supply both --kernel and --cli, or --report on its own")
    verdict = report(args.report) if args.report else measure(args.kernel, args.cli)
    print(json.dumps(verdict, indent=2))
