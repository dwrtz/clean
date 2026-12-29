"""Diagnostic-only phase timers for the actual stock and selected walkers."""
import csv
import os
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from screen import BUILD, FLAGS, HERE, check, digest, run, save
from stage import read

MODES = ["single", "stock", "trial"]
ROUNDS = 6
FIELDS = "workers,relative,full,enum_ns,io_ns,scan_ns,format_ns,queue_ns,wait_ns,retired_ns"


def instrument(home, out, shared):
    verified = home / "verified"
    src = out / "src"
    shutil.copytree(verified / "source", src)
    base = (HERE.parent / "scheduler.h").read_text()
    clock = base[base.index("#include <time.h>"):base.index("static struct {")]
    clock = clock.replace("WAIT, OTHER", "WAIT, QUEUE, OTHER").replace(
        "static int instrument, pooled, keep_workers, prioritize;", "static const int instrument=1;")
    clock += r"""
static size_t paths[TREE_THREADS+1][2];
static void report_phases(int active) {
    ns end=clock_ns(), totals[STAGES]={0}, retired=0;
    size_t relative=0, full=0;
    for (int i=0;i<=active;++i) {
        for (int k=0;k<STAGES;++k) totals[k]+=wall[i][k];
        if (i) retired+=end-finished[i];
        relative+=paths[i][0];
        full+=paths[i][1];
    }
    fprintf(stderr,"%d,%zu,%zu,%llu,%llu,%llu,%llu,%llu,%llu,%llu\n",
        active,relative,full,totals[ENUMERATE],totals[FILE_IO],totals[SCAN_LINES],
        totals[FORMAT],totals[QUEUE],totals[WAIT],retired);
}
"""
    tree = src / "tree.h"
    code = tree.read_text()

    def replace(old, new):
        nonlocal code
        check(code.count(old) == 1, "unexpected profile site: " + old)
        code = code.replace(old, new)

    where = "static int tree_read(struct tree_worker *w,struct tree_file *file);"
    replace(where, clock + where)
    phases = {"tree_read": "FILE_IO", "tree_collect": "ENUMERATE", "tree_scan": "SCAN_LINES",
              "tree_emit": "FORMAT"}
    if shared:
        phases.update(tree_share="QUEUE", tree_drain="QUEUE")
    for name, stage in phases.items():
        result = "void" if name == "tree_drain" else "int"
        start = code.rindex(f"static {result} {name}(")
        signature = code[start:code.index("{", start)+1]
        replace(signature, signature + "\n    PHASE(" + stage + ");")
    replace("    int fd=openat(file->dir,", "    ++paths[slot][file->dir==AT_FDCWD];\n    int fd=openat(file->dir,")
    replace("    w->scratch=scratch;", "    slot=1+atomic_fetch_add(&serial,1);\n    since=0;\n    w->scratch=scratch;")
    replace("    w->scratch=NULL;", "    finished[slot]=clock_ns();\n    w->scratch=NULL;")
    replace("    int status=1;", "    report_phases(active);\n    int status=1;")
    if shared:
        replace("            ++q->sleepers;", "            PHASE(WAIT);\n            ++q->sleepers;")
        replace("            int fd=root_fd;", "            PHASE(ENUMERATE);\n            int fd=root_fd;")
    tree.write_text(code)
    run(out, "clang", *FLAGS, "-I" + str(verified), "src/g3.c", "-pthread", "-o", "instrumented")
    return dict(source=digest(verified / "source/tree.h"), instrumented=digest(tree),
                binary=digest(out / "instrumented"))


def main(folder):
    out = folder / "phases"
    out.mkdir()
    freeze = read(folder / "screen-freeze.json")
    trial = folder / "trial/examples/blood/build"
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        tmp = Path(tmp)
        metadata = {}
        tools = {}
        for name, home in (("stock", BUILD), ("trial", trial)):
            metadata[name] = instrument(home, tmp / name, name == "trial")
            tools[name] = tmp / name / "instrumented"
            candidate = "stock" if name == "stock" else read(folder / "screen.json")["selected"]
            check(metadata[name]["source"] == freeze["binaries"][candidate]["source"], "wrong scheduler")
        metadata.update(script=digest(Path(__file__)), timer=digest(HERE.parent / "scheduler.h"))
        env = dict(os.environ, LC_ALL="C")
        env.pop("RIPGREP_CONFIG_PATH", None)
        args = ["-n", "pub fn", "corpus/compiler"]
        ref = subprocess.check_output(["rg", *args], cwd=BUILD, env=env)
        expected = sorted(ref.split(b"\n"))
        check(len(expected)-1 == 16120, "unexpected compiler output")
        rng = random.Random(273)
        with (out / "phases.csv").open("w") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(("round,case," + FIELDS).split(","))
            for i in range(-1, ROUNDS):
                order = MODES.copy()
                rng.shuffle(order)
                for mode in order:
                    cmd = [tools.get(mode, tools["stock"]), "--strict-fast"]
                    if mode == "single":
                        cmd.append("-j1")
                    p = subprocess.run(cmd + args, env=env, cwd=BUILD, timeout=15,
                                       capture_output=True, check=True)
                    check(sorted(p.stdout.split(b"\n")) == expected, "profile mismatch")
                    counts = list(map(int, p.stderr.split(b",")))
                    check(counts[0] == (1 if mode == "single" else 6) and
                          sum(counts[1:3]) == 2388, "worker or file count")
                    if i >= 0:
                        writer.writerow([i, mode, *counts])
        save(out / "phase-builds.json", metadata)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
