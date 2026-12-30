"""Observe actual file descriptor lifetimes, including failed traversals."""
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from recipes import HERE, OPEN, check, digest, run, save, widths

FAULTS = ("none", "open", "read", "close")
FILES = 449


def instrument(tree):
    def edit(old, new):
        nonlocal tree
        check(tree.count(old) == 1, "changed ownership site " + old)
        tree = tree.replace(old, new)

    edit('#include "transfer.c"', '#include "transfer.c"\n' + (HERE / "handles.c").read_text())
    edit("jobs=(int)sysconf(_SC_NPROCESSORS_ONLN);", 'jobs=atoi(getenv("LANES"));')
    edit("int owned=openat(", "int owned=probe_open(path,")
    edit("int fd=openat(file->dir,", "int fd=probe_open(file->path,file->dir,")
    edit("        j->dir=dir;", """        j->dir=dir;
        if (leaf==SIZE_MAX) probe_move(dir,path,OWNED,PUBLISHED);""")
    edit("                    if (tree_scan_fd(w,&file,owned))", """                    probe_move(owned,path,OWNED,READING);
                    if (tree_scan_fd(w,&file,owned))""")
    edit("    return tree_scan_fd(w,file,fd);", """    probe_move(fd,file->path,OWNED,READING);
    return tree_scan_fd(w,file,fd);""")
    edit("                if (j->leaf==SIZE_MAX) {", """                if (j->leaf==SIZE_MAX) {
                    probe_move(j->dir,j->path,PUBLISHED,READING);""")
    start = tree.index("int fd) {\n    size_t used=0,offset=1;")
    end = tree.index("/* Root is the sole", start)
    scan = tree[start:end]
    edit(scan, scan.replace("close(fd)", "probe_close(fd)").replace("read(fd,", "probe_read(fd,"))
    edit("            pthread_cond_destroy(&q.ready);", """            if (q.active || q.count) abort();
            probe_end();
            pthread_cond_destroy(&q.ready);""")
    return tree


def validate(data, name):
    check(data["script"] == digest(Path(__file__)) and data["probe"] == digest(HERE / "handles.c")
          and len(data["cases"]) == 8, "stale ownership tests")
    for i, case in enumerate(data["cases"]):
        lanes, fault, attempts, opened, shared, claimed, local, closed, peak, injected = case
        check(lanes == (1 if i < 4 else 4) and fault == FAULTS[i % 4] and
              1 <= peak <= min(opened, 81) and opened == closed == local + claimed
              and shared == claimed and min(local, claimed) >= 0 and
              attempts == opened + (fault == "open") and injected == (fault != "none"),
              "descriptor imbalance")
        if fault != "open":
            check(opened == FILES and shared >= 3, "incomplete scan after failure")
            if lanes == 1:
                check(claimed == 64 // OPEN[name] and peak == claimed + 1,
                      "missing saturation or local fallback")


def exercise(root, name):
    v = root / "build/verified"
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        d = Path(tmp)
        shutil.copytree(v / "source", d / "src")
        tree = d / "src/tree.h"
        report = dict(source=digest(tree), script=digest(Path(__file__)),
                      probe=digest(HERE / "handles.c"), cases=[])
        tree.write_text(instrument(tree.read_text()))
        run(d, "clang", *widths.FLAGS, "-I" + str(v), "src/g3.c", "-pthread", "-o", "audit")
        report.update(binary=digest(d / "audit"), instrumented=digest(tree))
        for i in range(FILES):
            p = d / "files" / str(i % 23)
            p.mkdir(parents=True, exist_ok=True)
            (p / str(i)).write_bytes(b"pub fn\n" * (1 + i % 5))
        args = ["-n", "pub fn", "files"]
        env = dict(os.environ, LC_ALL="C")
        env.pop("RIPGREP_CONFIG_PATH", None)
        ref = subprocess.check_output(["rg", *args], cwd=d, env=env)
        for lanes in (1, 4):
            for fault in FAULTS:
                p = subprocess.run(["./audit", "--strict-fast", *args], cwd=d,
                    timeout=12, capture_output=True, env=dict(env, LANES=str(lanes), FAULT=fault))
                head, _, errors = p.stderr.partition(b"\n")
                check(head.startswith(b"handles "), "missing audit " + repr(p.stderr))
                if fault == "none":
                    check(not errors and p.returncode == 0 and
                          sorted(p.stdout.splitlines()) == sorted(ref.splitlines()), "bad scan")
                else:
                    check(p.returncode == 2 and not p.stdout and b"outside fast profile" in errors,
                          "failed traversal published output")
                report["cases"].append([lanes, fault, *map(int, head.split()[1:])])
        validate(report, name)
        save(root / "handles.json", report)
        print("All descriptors accounted for on normal and failed opens, reads and closes.", flush=True)
