"""Public search, diagnostics, then one sealed fresh comparison per executable."""
import argparse
import csv
import gzip
import hashlib
import math
import os
import secrets
import shutil
import statistics
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
import compiler as cc
import differential
from compiler import HERE, BLOOD, BUILD, BASE, CONTROL, SEARCH, digest, run, save, read, check

FLAGS = ("-std=c17", "-O3", "-D_DARWIN_C_SOURCE", "-Wall", "-Wextra", "-Werror")
REF = {"cgrep": BUILD / "bin/rg", "cjq": BUILD / "bin/jq"}
PUBLIC = {"dev_names": "independent/Packages", "arch_count": "independent/Packages",
          "description": "independent/Packages", "absent_lines": "independent/Packages",
          "big_packages": "independent/packages.json", "package_fields": "independent/packages.ndjson",
          "slow_nodes": "independent/readings.ndjson", "json_select": "corpus/events.ndjson"}


def paths(folder, names):
    return {str(n): digest(folder / n) for n in names}


def dependencies():
    return dict(sources=paths(HERE, ["compiler.py", "bench.py", "grep.in", "json.in", "contract.clean",
                                     "QueryAgent.lean", "QuerySpec.lean", "QueryProof.lean", "QuerySource.lean",
                                     "duel.c", "bandwidth.c", "counters.c", "io.c", "differential.py"]),
                training=paths(BUILD, sorted(set(PUBLIC.values()))),
                scripts=paths(BLOOD, ["lab/command.h", "tune/build.sh", "tune/loop.c",
                                      "tune/workloads.h", "policy.c"]),
                cc=run(BUILD, "clang", "--version", capture_output=True).stdout,
                controls={k: digest(v) for k, v in CONTROL.items()},
                refs={k: digest(v) for k, v in REF.items()})


def arm(job):
    job.mkdir(parents=True, exist_ok=True)
    for name in ("duel", "io", "bandwidth"):
        run(job, "clang", *FLAGS, "-I", BLOOD / "lab", "-I", BASE, HERE / (name + ".c"), "-o", name)


def native(binary, src, tool, out):
    unit = "g3" if tool == "cgrep" else "j6"
    run(out, "clang", *FLAGS, "-I", src, "-I", src / "source", f'-DUNIT="{unit}.c"',
        HERE / "counters.c", "-pthread", "-o", tool + "-counters")
    asm = run(out, "otool", "-tvV", binary, capture_output=True).stdout.split("\n", 1)[1].encode()
    (out / (tool + ".s.gz")).write_bytes(gzip.compress(asm, mtime=0))
    return dict(binary=digest(binary), disassembly=hashlib.sha256(asm).hexdigest(),
                counters=digest(out / (tool + "-counters")))


def setup(job):
    cc.controls()
    data = dependencies()
    arm(job)
    data["programs"] = paths(job, ["duel", "io", "bandwidth"])
    data["cases"] = {}
    for name in ["control", *SEARCH]:
        folder = job / name
        folder.mkdir()
        if name == "control":
            src, binaries = BASE, CONTROL
        else:
            params = cc.plan(name, name)
            cc.quick(folder, params)
            save(folder / "tests.json", differential.test(folder / "build"))
            save(folder / "plan.json", params)
            src = folder / "build/verified"
            binaries = {t: folder / "build" / t for t in CONTROL}
        data["cases"][name] = {t: native(b, src, t, folder) for t, b in binaries.items()}
    save(job / "search.json", data)


def challenge(root, job, final=False):
    phase = "final" if final else "screen"
    cwd = root if final else BUILD
    out = root if final else job
    for t, r in REF.items():
        if final or root.name == next(iter(SEARCH)):
            run(cwd, job / "duel", "ref", phase, t, r, out)
        path = root / (t + ".csv")
        with path.open("x") as f:
            run(cwd, job / "duel", "run", phase, t, out, CONTROL[t], root / "build" / t, stdout=f)
        judge(job, path, final)


def judge(job, path, final):
    with path.open() as f:
        text = run(job, job / "duel", "judge", "final" if final else "screen", path.stem,
                   stdin=f, capture_output=True).stdout
    print(path.parent.name, path.name, text, flush=True)
    return text


def screen(job):
    data = read(job / "search.json")
    check(all(data[k] == v for k, v in dependencies().items()), "changed search input")
    check(paths(job, data["programs"]) == data["programs"], "changed timer")
    for name in SEARCH:
        challenge(job / name, job)
    with (job / "bandwidth.csv").open("x") as f:
        run(job, "./bandwidth", stdout=f)
    for name in ["control", *SEARCH]:
        folder = job / name
        for t, r in REF.items():
            binary = folder / (t + "-counters")
            check(digest(binary) == data["cases"][name][t]["counters"], "changed counters")
            with (folder / (t + "-pmu.csv")).open("x") as f:
                f.write("workload,round,elapsed_ns,cycles,instructions,user_ticks,system_ticks\n")
                f.flush()
                run(BUILD, job / "duel", "counters", "screen", t, r, binary, stderr=f)
