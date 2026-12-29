#!/usr/bin/env python3
"""Compare queue policies or file I/O choices in a private build of cgrep."""
import csv
import hashlib
import os
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

root = Path(__file__).resolve().parents[2]
build = root / "build"
checked = (build / "verified").resolve(strict=True)
out = Path(tempfile.mkdtemp(dir=build, prefix="tree-lab."))
print(out, flush=True)
if not (checked / "verified").exists():
    raise SystemExit("run make check first")
shutil.copytree(checked / "source", out / "src")
tree = out / "src/tree.h"
source = tree.read_text()
io = sys.argv[1:] == ["--reads"]


def replace(old, new):
    global source
    if source.count(old) != 1:
        raise ValueError("unexpected tree source at " + old)
    source = source.replace(old, new)


# Keep every scheduling and measurement hook out of the shipped translation unit.
replace("/* The main thread collects", '#include "scheduler.h"\n/* The main thread collects')
for function, phase in (("tree_read", "FILE_IO"), ("tree_collect", "ENUMERATE"),
                        ("tree_emit", "FORMAT"), ("tree_scan", "SCAN_LINES")):
    start = source.rindex("static int " + function + "(")
    end = source.index("{", start) + 1
    replace(source[start:end], source[start:end] + "\n    PHASE(" + phase + ");")
replace("if (!w && p->split)", "if (!w && p->split && !pooled)")
replace("int sub=openat(fd,name,", "if (pooled && w && publish_dir(path)) continue;\n"
                                 "            int sub=openat(fd,name,")
replace("    int rc=tree_collect(&p,", "    configure(&p,single,sort);\n    int rc=tree_collect(&p,")
replace("    int jobs=1;", "    order_roots(p);\n    int jobs=1;")
replace("(size_t)active*batch<p->count", "(pooled || (size_t)active*batch<p->count)")
replace("    while (!w->failed) {", """    slot=1+atomic_fetch_add(&serial,1);
    since=0;
    if (pooled) run_pool(w);
    else while (!w->failed) {""")
replace("    w->scratch=NULL;", "    finished[slot]=clock_ns();\n    w->scratch=NULL;")
replace("    int status=1;", "    report_pool(active);\n    int status=1;")
if io:
    # Exercise the existing full-path fallback on this immutable corpus.
    # Read size is independent of how the descriptor was opened. Neither
    # change treats short reads as EOF or alters the growing-line logic.
    replace('#include "scheduler.h"', '#include "scheduler.h"\n'
            'static int full_paths;\nstatic size_t initial_read;')
    replace("    configure(&p,single,sort);", """    configure(&p,single,sort);
    full_paths = getenv("FULL_PATHS") != NULL;
    initial_read = getenv("BIG_READ") ? 4*TREE_CHUNK : TREE_CHUNK;""")
    replace("if (base==AT_FDCWD && p->ndirs<TREE_DIRS)",
            "if (!full_paths && base==AT_FDCWD && p->ndirs<TREE_DIRS)")
    replace("2*used : TREE_CHUNK;", "2*used : initial_read;")
tree.write_text(source)
shutil.copy(root / "lab/apple/scheduler.h", out / "src")
flags = ["-std=c17", "-O3", "-D_DARWIN_C_SOURCE", "-Wall", "-Wextra", "-Werror",
         "-I" + str(checked), "-pthread"]
subprocess.run([os.getenv("HOST_CC", "cc"), *flags, "src/g3.c", "-o", "profile"],
               cwd=out, check=True)
# Every trial is a new process. Sorting and comparison happen after the timed pipe closes.
modes = {"single": [], "stock": [], "retire": ["POOL"], "wait": ["POOL","WAIT"],
         "links": ["POOL","LINKS"], "both": ["POOL","LINKS","WAIT"]}
env = {k: v for k, v in os.environ.items()
       if k not in {"POOL","LINKS","WAIT","PROFILE","FULL_PATHS","BIG_READ","RIPGREP_CONFIG_PATH"}}
env["LC_ALL"] = "C"
if sys.argv[1:] == ["--test"]:
    subprocess.run([os.getenv("HOST_CC", "cc"), *flags, "-DTEST_RETIRE",
                    "src/g3.c", "-o", "stress"], cwd=out, check=True)
    path = out / "narrow/parent/child"
    path.mkdir(parents=True)
    (path / "file").write_text("pub fn\n")
    for name in ("retire", "wait", "links", "both"):
        proc = subprocess.run(["./stress", "--strict-fast", "-n", "pub fn", "narrow"],
                              cwd=out, env={**env, **dict.fromkeys(modes[name], "1")},
                              capture_output=True, check=True, timeout=5)
        workers, early, late, *_ = map(int, proc.stderr.split(b","))
        waiting = "WAIT" in modes[name]
        if (workers < 2 or bool(early) == waiting or late != int(not waiting)
                or proc.stdout != b"narrow/parent/child/file:1:pub fn\n"):
            raise ValueError(f"retirement test failed for {name}: {proc}")
        print(name, "early", early, "late", late)
    sys.exit(0)
if io:
    modes = {mode + suffix: switches for mode in ("single", "stock")
             for suffix, switches in (("", []), ("-128k", ["BIG_READ"]),
                                      ("-path", ["FULL_PATHS"]),
                                      ("-path-128k", ["FULL_PATHS", "BIG_READ"]))}
elif sys.argv[1:]:
    raise SystemExit("usage: profile.py [--test | --reads]")
ref = subprocess.check_output(["rg","-n","pub fn","corpus/compiler"], cwd=build, env=env)
expected = sorted(ref.split(b"\n"))
records = []
rng = random.Random(351)
for diagnostic, rounds in ((0, 14), (1, 4)):
    for j in range(-1, rounds):
        order = list(modes)
        rng.shuffle(order)
        for name in order:
            opts = dict.fromkeys(modes[name], "1")
            if diagnostic:
                opts["PROFILE"] = "1"
            cmd = [out / "profile", "--strict-fast"]
            if name.startswith("single"):
                cmd.append("-j1")
            cmd.extend(["-n", "pub fn", "corpus/compiler"])
            start = time.perf_counter_ns()
            proc = subprocess.run(cmd, cwd=build, env={**env, **opts}, capture_output=True,
                                  check=True, timeout=15)
            elapsed = time.perf_counter_ns() - start
            if sorted(proc.stdout.split(b"\n")) != expected:
                raise ValueError("output mismatch for " + name)
            counters = list(map(int, proc.stderr.split(b",")))
            if io and counters[0] != (1 if name.startswith("single") else 6):
                raise ValueError("unexpected worker count for " + name)
            if j >= 0:
                records.append([diagnostic,j,name,elapsed,*counters])
with (out / "samples.csv").open("w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow("profile,round,case,wall_ns,workers,early,late,enum_ns,io_ns,scan_ns,format_ns,wait_ns,retired_ns".split(","))
    writer.writerows(records)
for name in modes:
    plain = [r for r in records if not r[0] and r[2] == name]
    samples = [r for r in records if r[0] and r[2] == name]
    print(name, statistics.median(r[3] for r in plain)/1e6,
          [statistics.median(r[i] for r in samples) for i in range(4,13)])
print("sorted output SHA-256", hashlib.sha256(b"\n".join(expected)).hexdigest())
