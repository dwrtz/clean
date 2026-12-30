"""Diagnose public numbered searches in separate, instrumented builds."""
import argparse
import csv
import hashlib
import os
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from statistics import median

sys.dont_write_bytecode = True
import contest
from recipes import ARMS, BUILD, HERE, OPEN, RESULTS, check, digest, read, run, save, trial, widths
import calls
import phases

MODES = ("single", *ARMS)
ROUNDS = 8
COLUMNS = {"phases": phases.FIELDS.split(","),
           "calls": ["workers"] + [key + suffix for key in (*calls.OPS, "producer")
                                   for suffix in ("_ns", "_n")]}


def hooks():
    files = [Path(__file__), trial.HERE / "calls.h", trial.HERE / "calls.py",
             trial.WORKERS / "phases.py", HERE.parent / "scheduler.h"]
    return {p.name: digest(p) for p in files}


def extend(text, name, kind):
    def edit(old, new):
        nonlocal text
        check(text.count(old) == 1, "changed probe site " + old)
        text = text.replace(old, new)

    if kind == "calls":
        edit("CLOSE_FILE, NOPS", "CLOSE_FILE, PRODUCER, NOPS")
        if name in OPEN:
            op = "openat(fd,name,O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC)"
            edit(op, "MEASURE(PRODUCER," + op + ")")
    elif name in OPEN:
        edit("                    int owned=openat(", """                    PHASE(FILE_IO);
                    ++paths[slot][0];
                    int owned=openat(""")
        edit("    size_t used=0,offset=1;", """    PHASE(FILE_IO);
    size_t used=0,offset=1;""")
    return text


def build(home, out, name, kind):
    if kind == "phases":
        meta = phases.instrument(home, out, True)
        tool = "instrumented"
    else:
        meta = calls.instrument(home, out, False)
        tool = "trace"
    tree = out / "src/tree.h"
    tree.write_text(extend(tree.read_text(), name, kind))
    run(out, "clang", *widths.FLAGS, "-I" + str(home / "verified"),
        "src/g3.c", "-pthread", "-o", tool)
    return dict(source=meta["source"], instrumented=digest(tree), binary=digest(out / tool))


def schedule():
    rng = random.Random(1977)
    for i in range(-1, ROUNDS):
        order = list(MODES)
        rng.shuffle(order)
        for mode in order:
            yield i, mode


def collect(job):
    info, _ = contest.select(job, True)
    check(contest.freeze(job) == read(job / "holdout/freeze.json"), "changed build")
    dest = job / "profile"
    dest.mkdir()
    env = dict(os.environ, LC_ALL="C")
    env.pop("RIPGREP_CONFIG_PATH", None)
    args = ["-n", "pub fn", "corpus/compiler"]
    ref = sorted(subprocess.check_output(["rg", *args], cwd=BUILD, env=env).split(b"\n"))
    data = dict(hooks=hooks(), oracle=hashlib.sha256(b"\n".join(ref)).hexdigest())
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        root = Path(tmp)
        for name in ARMS:
            home = BUILD / "m4" if name == "m4" else job / "proofs" / name / "build"
            data[name] = {k: build(home, root / name / k, name, k) for k in COLUMNS}
        save(dest / "tools.json", data)
        for kind, columns in COLUMNS.items():
            with (dest / (kind + ".csv")).open("x") as f:
                w = csv.writer(f, lineterminator="\n")
                w.writerow(["round", "walker", *columns])
                for i, mode in schedule():
                    name = "m4" if mode == "single" else mode
                    exe = root / name / kind / ("trace" if kind == "calls" else "instrumented")
                    check(digest(exe) == data[name][kind]["binary"], "different probe binary")
                    cmd = [exe, "--strict-fast"] + (["-j1"] if mode == "single" else [])
                    p = subprocess.run([*cmd, *args], cwd=BUILD, env=env,
                                       timeout=15, capture_output=True, check=True)
                    check(sorted(p.stdout.split(b"\n")) == ref, "wrong diagnostic output")
                    if i >= 0:
                        w.writerow([i, mode, *map(int, p.stderr.split(b","))])
    report(dest, info)


def report(dest, info):
    data = read(dest / "tools.json")
    check(data["hooks"] == hooks() and data["oracle"] ==
          read(trial.WORKERS / "results/pilot.json")["sorted_output_sha256"], "changed diagnostics")
    for kind, columns in COLUMNS.items():
        with (dest / (kind + ".csv")).open() as f:
            reader = csv.DictReader(f)
            check(reader.fieldnames == ["round", "walker", *columns], "wrong profile header")
            rows = list(reader)
        check([(int(r["round"]), r["walker"]) for r in rows] ==
              [(i, m) for i, m in schedule() if i >= 0], "wrong profile order")
        times = [k for k in columns if k.endswith("_ns")]
        print("Walker", *times)
        for name in MODES:
            if name != "single":
                check(data[name][kind]["source"] == info["binaries"][name]["source"],
                      "profiled different code")
            group = [r for r in rows if r["walker"] == name]
            for r in group:
                check(int(r["workers"]) == (1 if name == "single" else 4)
                      and all(int(r[k]) >= 0 for k in columns), "wrong profile")
                if kind == "phases":
                    check(int(r["relative"]) + int(r["full"]) == 2388, "missing files")
                else:
                    producer = 2388 // OPEN[name] if name in OPEN else 0
                    check(int(r["subdir_n"]) == 190 and int(r["stream_n"]) == int(r["finish_n"]) == 191
                          and int(r["producer_n"]) == producer and int(r["open_file_n"]) == 2388 - producer
                          and int(r["close_file_n"]) == 2388, "wrong open or close counts")
            print(f"{name:8}", *[f"{median(int(r[k]) for r in group)/1e6:.3f}" for k in times])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--collect", type=Path)
    args = p.parse_args()
    if args.collect:
        collect(args.collect.resolve())
    else:
        report(RESULTS / "profile", read(RESULTS / "screen-freeze.json"))
