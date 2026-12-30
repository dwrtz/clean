"""Separate diagnostic runs for summed elapsed and thread CPU time."""
import csv
import hashlib
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from trial import BUILD, CONTROL, FLAGS, WORKERS, check, digest, read, run, save, select, snapshot
from phases import FIELDS, instrument

MODES = ("single", "stock", CONTROL, "trial")
ROUNDS = 8


def measure(out):
    info, name = select(out, True)
    check(snapshot(out / "trial", info, name) == read(out / "trial/proof.json")["snapshot"],
          "wrong finalist")
    d = out / "diagnostics"
    d.mkdir()
    meta = dict(timer=digest(WORKERS.parent / "scheduler.h"), script=digest(Path(__file__)))
    args = ["-n", "pub fn", "corpus/compiler"]
    env = dict(os.environ, LC_ALL="C")
    env.pop("RIPGREP_CONFIG_PATH", None)
    expected = sorted(subprocess.check_output(["rg", *args], env=env, cwd=BUILD).split(b"\n"))
    check(len(expected) == 16121, "public compiler corpus changed")
    meta["oracle"] = hashlib.sha256(b"\n".join(expected)).hexdigest()
    with tempfile.TemporaryDirectory(dir=d) as tmp:
        tools = {}
        for case, home in (("stock", BUILD), (CONTROL, out / ("src-" + CONTROL) / "build"),
                           ("trial", out / "trial/build")):
            dest = Path(tmp) / case
            record = instrument(home, dest, case != "stock")
            which = name if case == "trial" else case
            check(record["source"] == info["binaries"][which]["source"], "different traversal")
            tools["wall", case] = dest / "instrumented"
            tree = dest / "src/tree.h"
            text = tree.read_text()
            # Cross-thread timestamps can only be subtracted on the wall clock.
            for old, new in (("CLOCK_MONOTONIC", "CLOCK_THREAD_CPUTIME_ID"),
                             ("if (i) retired+=end-finished[i];", "(void)end;")):
                check(text.count(old) == 1, "changed profile site")
                text = text.replace(old, new)
            tree.write_text(text)
            run(dest, "clang", *FLAGS, "-I" + str(home / "verified"),
                "src/g3.c", "-pthread", "-o", "cpu")
            tools["cpu", case] = dest / "cpu"
            meta[case] = dict(record, cpu_source=digest(tree), cpu_binary=digest(dest / "cpu"))
        save(d / "builds.json", meta)
        rng = random.Random(7082)
        with (d / "phases.csv").open("x") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(("round,clock,case," + FIELDS).split(","))
            for i in range(-1, ROUNDS):
                order = [(clock, case) for clock in ("cpu", "wall") for case in MODES]
                rng.shuffle(order)
                for clock, case in order:
                    cmd = [tools[clock, "stock" if case == "single" else case], "--strict-fast"]
                    if case == "single":
                        cmd.append("-j1")
                    p = subprocess.run(cmd + args, capture_output=True, check=True, cwd=BUILD,
                                       env=env, timeout=15)
                    check(sorted(p.stdout.split(b"\n")) == expected, "profile output mismatch")
                    counts = list(map(int, p.stderr.split(b",")))
                    check(counts[0] == (1 if case == "single" else 6) and
                          sum(counts[1:3]) == 2388, "wrong workers or files")
                    if i >= 0:
                        writer.writerow([i, clock, case, *counts])


if __name__ == "__main__":
    measure(Path(sys.argv[1]).resolve())
