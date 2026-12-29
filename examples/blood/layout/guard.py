"""Combined cgrep vote. A change to either scanner must protect the other."""
import hashlib
import os
import random
import secrets
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.dont_write_bytecode = True
from diagnose import BLOOD, packages

sys.path.insert(0, str(BLOOD / "five"))
from confirm import ARGS, TASKS as FIVE, TOOLS, corpus
from optimize import check, digest, save, score

SHORT = ["l", "li", "lib", "libc"]
PAIRS = 32
TASKS = SHORT + FIVE


def arguments(task):
    return [*ARGS[:-1], task if task in SHORT else "ERROR"]


def inputs(task, seed):
    return packages(seed) if task in SHORT else corpus(task, seed)


def policy():
    return dict(guard=digest(Path(__file__)), packages=digest(BLOOD / "layout/diagnose.py"),
                logs=digest(BLOOD / "five/confirm.py"), pairs=PAIRS,
                commands={t: arguments(t) for t in TASKS})


def vote(rows, kernel, primary):
    check(primary in (SHORT, FIVE), "unknown scanner")
    costs = score(rows, TOOLS, TASKS, PAIRS)
    check(len({r["sha256"] for r in rows}) == len(rows), "reused holdout")
    for row in rows:
        check(row["count"] > 0 and row["outputs"] == {c: row["count"] for c in TOOLS},
              "missing output parity")
    ratios, wins, lower = {}, {}, {}
    for task in TASKS:
        batch = [row for row in rows if row["task"] == task]
        check(all(a["order"] == b["order"][::-1] for a, b in zip(batch, batch[1:])),
              "order did not alternate")
        ratios[task] = costs["before"][task] / costs["after"][task]
        pairs = sorted(r["ns"]["before"] / r["ns"]["after"] for r in batch)
        wins[task] = sum(r > 1 for r in pairs)
        # P(Binomial(32, 0.5) <= 10) = 0.02505. Use the 11th order statistic.
        if task not in primary:
            lower[task] = pairs[10]
    speedup = (sum(costs["before"][t] for t in primary) /
               sum(costs["after"][t] for t in primary))
    failures = []
    if kernel != "PROMOTE":
        failures.append("kernel veto")
    if speedup < 1.02 or sum(wins[t] for t in primary) < .70 * PAIRS * len(primary):
        failures.append("insufficient CLI gain")
    failures.extend("regression on " + t for t in TASKS if ratios[t] < 1)
    failures.extend("uncertain protection on " + t for t in lower if lower[t] < 1 / 1.03)
    return dict(decision="KEEP" if failures else "PROMOTE", reasons=failures, kernel=kernel,
                primary=primary, speedup=speedup, ns=costs, ratios=ratios, wins=wins, lower=lower)


def replay_inputs(rows):
    for r in rows:
        data = inputs(r["task"], r["seed"])
        check(hashlib.sha256(data).hexdigest() == r["sha256"], "different input")
        if r["task"] in SHORT:
            key = r["task"].encode()
            count = sum(key in line for line in data.split(b"\n"))
        else:
            count = data.count(b"ERROR")
        check(count == r["count"], "different count")


def measure(out, rebuild, primary):
    """rebuild(dest) must validate the kernel trial and reconstruct both executables."""
    os.environ.pop("RIPGREP_CONFIG_PATH", None)
    os.environ["LC_ALL"] = "C"
    oracle = shutil.which("rg")
    check(oracle, "missing ripgrep")
    rg = Path(oracle).resolve()

    def freeze(dest):
        return dict(**rebuild(dest), **policy(), primary=primary, rg=digest(rg))

    frozen = freeze(out)
    path = out / "cli-freeze.json"
    save(path, frozen)
    record = dict(freeze=digest(path), rows=[], result=dict(decision="KEEP", incomplete=True))
    log = out / "cli.json"
    save(log, record)
    start_order = {t: secrets.randbelow(2) for t in TASKS}
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        data = Path(tmp) / "file"
        for i in range(PAIRS):
            tasks = TASKS.copy()
            random.SystemRandom().shuffle(tasks)
            for task in tasks:
                # Use a disjoint seed domain from the 32-bit kernel screen.
                seed = secrets.randbits(63) + 2**63
                data.write_bytes(inputs(task, seed))
                sha = digest(data)
                args = arguments(task)
                ref = subprocess.check_output([rg, *args[1:], data])
                order = TOOLS if (i + start_order[task]) % 2 else TOOLS[::-1]
                ns, outputs = {}, {}
                for c in order:
                    check(digest(out / c) == frozen["binaries"][c], "changed executable")
                    cmd = [out / c, *args, data]
                    start = time.perf_counter_ns()
                    got = subprocess.check_output(cmd)
                    ns[c] = time.perf_counter_ns() - start
                    check(got == ref, "output differs from rg")
                    outputs[c] = int(got)
                check(digest(data) == sha, "changed holdout")
                record["rows"].append(dict(task=task, seed=seed, sha256=sha, count=int(ref),
                                           order=order, outputs=outputs, ns=ns))
                save(log, record)
        check(frozen == freeze(Path(tmp)) and record["freeze"] == digest(path) and
              all(digest(out / c) == frozen["binaries"][c] for c in TOOLS), "inputs changed")
    record["result"] = vote(record["rows"], frozen["kernel_vote"], primary)
    save(log, record)
    return record["result"]
