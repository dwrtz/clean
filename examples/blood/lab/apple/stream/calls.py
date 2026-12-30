"""Measure specific calls in private builds, including a one-worker queue control."""
import csv
import os
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from statistics import median

sys.dont_write_bytecode = True
from trial import (BUILD, CONTROL, FLAGS, HERE, check, digest, read, run, save, select, snapshot)

MODES = ("stock", CONTROL, "trial", "serial")
N = 8
OPS = ("subdir", "stream", "entry", "duplicate", "finish", "open_file", "read_file", "close_file")


def instrument(home, dest, serial):
    source = home / "verified/source"
    src = dest / "src"
    shutil.copytree(source, src)
    target = src / "tree.h"
    text = target.read_text()
    sites = [
        ("SUBDIR", "openat(fd,name,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC)"),
        ("STREAM", "fdopendir(fd)"),
        ("ENTRY", "readdir(dir)"),
        ("DUPLICATE", "fcntl(fd,F_DUPFD_CLOEXEC,0)"),
        ("FINISH", "closedir(dir)"),
        ("OPEN_FILE", "openat(file->dir,file->name,O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC)"),
        ("READ_FILE", "read(fd,w->data+used,w->capacity-used)"),
        ("CLOSE_FILE", "close(fd)"),
    ]
    if "open(local[0].path" in text:
        sites.append(("SUBDIR", "open(local[0].path,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC)"))
    for key, expr in sites:
        check(expr in text, "missing call site " + key)
        text = text.replace(expr, "MEASURE(" + key + "," + expr + ")")
    prefix = "static int tree_read(struct tree_worker *w,struct tree_file *file);"
    text = text.replace(prefix, (HERE / "calls.h").read_text() + prefix)
    text = text.replace("    w->scratch=scratch;", "    row_id=1+atomic_fetch_add(&next_row,1);\n    w->scratch=scratch;")
    text = text.replace("    int status=1;", "    dump_calls(active);\n    int status=1;")
    if serial:
        before = "if (!single) jobs=(int)sysconf(_SC_NPROCESSORS_ONLN);"
        check(text.count(before) == 1, "changed worker site")
        text = text.replace(before, "if (!single) jobs=1;")
    target.write_text(text)
    run(dest, "clang", *FLAGS, "-I" + str(home / "verified"), "src/g3.c", "-pthread", "-o", "trace")
    return dict(source=digest(source / "tree.h"), instrumented=digest(target), binary=digest(dest / "trace"))


def measure(out):
    info, name = select(out, True)
    check(snapshot(out / "trial", info, name) == read(out / "trial/proof.json")["snapshot"],
          "different verified CLI")
    dest = out / "calls"
    dest.mkdir()
    args = ["-n", "pub fn", "corpus/compiler"]
    env = dict(os.environ, LC_ALL="C")
    env.pop("RIPGREP_CONFIG_PATH", None)
    expected = sorted(subprocess.check_output(["rg", *args], env=env, cwd=BUILD).split(b"\n"))
    check(len(expected) == 16121, "changed output")
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        base = Path(tmp)
        metadata = dict(script=digest(Path(__file__)), hooks=digest(HERE / "calls.h"))
        for case in MODES:
            home = BUILD if case == "stock" else out / ("src-shared" if case == CONTROL else "trial") / "build"
            metadata[case] = instrument(home, base / case, case == "serial")
        save(dest / "calls.json", metadata)
        rng = random.Random(857)
        with (dest / "calls.csv").open("x") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(["round", "mode", "workers"] + [k + s for k in OPS for s in ("_ns", "_n")])
            for i in range(-1, N):
                order = list(MODES)
                rng.shuffle(order)
                for case in order:
                    p = subprocess.run([base / case / "trace", "--strict-fast", *args],
                                       cwd=BUILD, env=env, capture_output=True, timeout=15, check=True)
                    check(sorted(p.stdout.split(b"\n")) == expected, "wrong output " + case)
                    if i >= 0:
                        writer.writerow([i, case, *map(int, p.stderr.split(b","))])
    report(dest, info, name)


def report(dest, info, name):
    meta = read(dest / "calls.json")
    check(meta["script"] == digest(Path(__file__)) and meta["hooks"] == digest(HERE / "calls.h"),
          "changed call instrumentation")
    with (dest / "calls.csv").open() as f:
        rows = list(csv.DictReader(f))
    check(len(rows) == N * len(MODES), "missing diagnostic data")
    print("Summed elapsed ms", *OPS)
    for mode in MODES:
        group = [r for r in rows if r["mode"] == mode]
        which = name if mode in ("serial", "trial") else mode
        check(meta[mode]["source"] == info["binaries"][which]["source"] and
              [int(r["round"]) for r in group] == list(range(N)), "wrong call trace")
        check(all(int(r["workers"]) == (1 if mode == "serial" else 6)
                  and int(r["subdir_n"]) == 190 and int(r["stream_n"]) == int(r["finish_n"]) == 191
                  and int(r["open_file_n"]) == int(r["close_file_n"]) == 2388 for r in group),
              "wrong number of workers or files")
        print(mode, *[f"{median(int(r[k + '_ns']) for r in group)/1e6:.3f}" for k in OPS])


if __name__ == "__main__":
    measure(Path(sys.argv[1]).resolve())
