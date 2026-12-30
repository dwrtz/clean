"""Time traversal phases and specific calls in separate private executables."""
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
import race
from race import (BUILD, SRC, RESULTS, CANDIDATES, check, digest, read, save, trial, widths)
from phases import FIELDS, instrument
import calls

MODES = {"single": 1, "stock": 6, "list4": 4, "prior6": 6, "prior4": 4, "trial": 4}
COUNTS = ["workers"] + [key + suffix for key in calls.OPS for suffix in ("_ns", "_n")]
ROUNDS = 8


def hooks():
    return {p.name: digest(p) for p in (Path(__file__), trial.WORKERS / "phases.py",
            trial.HERE.parent / "scheduler.h", trial.HERE / "calls.py", trial.HERE / "calls.h")}


def prepare(src, mode, name):
    if mode.startswith("prior"):
        trial.prepare(src, CANDIDATES[name])
    if mode.endswith("4"):
        widths.header(src, "list4")
    return digest(src / "tree.h")


def profile(out):
    info, name = race.select(out, True)
    check(race.freeze(out) == read(out / "holdout/freeze.json"), "changed finalist")
    dest = out / "profile"
    dest.mkdir()
    env = dict(os.environ, LC_ALL="C")
    env.pop("RIPGREP_CONFIG_PATH", None)
    args = ["-n", "pub fn", "corpus/compiler"]
    ref = sorted(subprocess.check_output(["rg", *args], cwd=BUILD, env=env).split(b"\n"))
    meta = dict(hooks=hooks(), oracle=hashlib.sha256(b"\n".join(ref)).hexdigest(), selected=name)
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        root = Path(tmp)
        for mode in MODES:
            if mode == "single":
                continue
            base = root / mode
            home = base / "home"
            if mode == "stock":
                home = BUILD
            elif mode == "trial":
                home = out / "trial/build"
            else:
                shutil.copytree(SRC, home / "verified/source")
                shutil.copytree(SRC.parent / "Search", home / "verified/Search")
                prepare(home / "verified/source", mode, name)
            hooks_queue = mode in ("prior6", "prior4", "trial")
            meta[mode] = dict(phases=instrument(home, base / "phases", hooks_queue),
                              calls=calls.instrument(home, base / "calls", False))
        save(dest / "tools.json", meta)
        rng = random.Random(573)
        for kind, fields, tool in (("phases", FIELDS.split(","), "instrumented"),
                                   ("calls", COUNTS, "trace")):
            with (dest / (kind + ".csv")).open("x") as f:
                w = csv.writer(f, lineterminator="\n")
                w.writerow(["round", "walker", *fields])
                for i in range(-1, ROUNDS):
                    order = list(MODES)
                    rng.shuffle(order)
                    for mode in order:
                        exe = root / ("stock" if mode == "single" else mode) / kind / tool
                        cmd = [exe, "--strict-fast"] + (["-j1"] if mode == "single" else [])
                        p = subprocess.run([*cmd, *args], cwd=BUILD, env=env, timeout=15,
                                           capture_output=True, check=True)
                        check(sorted(p.stdout.split(b"\n")) == ref, "profile output differs")
                        if i >= 0:
                            w.writerow([i, mode, *map(int, p.stderr.split(b","))])
    report(dest, info, name)


def report(dest, info, name):
    meta = read(dest / "tools.json")
    check(meta["selected"] == name and meta["hooks"] == hooks() and
          meta["oracle"] == read(trial.WORKERS / "results/pilot.json")["sorted_output_sha256"],
          "unrecognized profile")
    for mode in MODES:
        if mode == "single":
            continue
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            shutil.copyfile(race.BLOOD / "tree.h", d / "tree.h")
            h = info["binaries"][name]["source"] if mode == "trial" else prepare(d, mode, name)
            check(all(meta[mode][k]["source"] == h for k in ("phases", "calls")), "changed profile source")
    for kind, fields in (("phases", FIELDS.split(",")), ("calls", COUNTS)):
        with (dest / (kind + ".csv")).open() as f:
            reader = csv.DictReader(f)
            check(reader.fieldnames == ["round", "walker", *fields], "wrong metrics")
            rows = list(reader)
        check(len(rows) == ROUNDS * len(MODES), "wrong sample count")
        times = [k for k in fields if k.endswith("_ns")]
        print("Walker", *times)
        for mode, workers in MODES.items():
            group = [r for r in rows if r["walker"] == mode]
            check([int(r["round"]) for r in group] == list(range(ROUNDS)), "wrong profile rounds")
            for r in group:
                check(int(r["workers"]) == workers and all(int(r[k]) >= 0 for k in fields), "bad workers")
                if kind == "phases":
                    check(int(r["relative"]) + int(r["full"]) == 2388, "missed a file")
                else:
                    check(int(r["subdir_n"]) == 190 and int(r["stream_n"]) == int(r["finish_n"]) == 191
                          and int(r["open_file_n"]) == int(r["close_file_n"]) == 2388, "wrong call counts")
            print(f"{mode:8}", *[f"{median(int(r[k]) for r in group)/1e6:.3f}" for k in times])


if __name__ == "__main__":
    if len(sys.argv) > 1:
        profile(Path(sys.argv[1]).resolve())
    else:
        report(RESULTS / "profile", *race.select(RESULTS, False))
