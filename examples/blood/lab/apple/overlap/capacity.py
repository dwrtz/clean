"""Exercise the checked functions at the real producer and consumer sites."""
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from widths import FLAGS, check, digest, run, save

LIMITS = (-1, 0, 1, 2, 3, 4, 5, 6, 10, 255)
FILES = 449


def instrument(text):
    def edit(old, new):
        nonlocal text
        check(text.count(old) == 1, "unexpected instrumentation site " + old)
        text = text.replace(old, new)

    edit("    if (!single) jobs=(int)sysconf(_SC_NPROCESSORS_ONLN);",
         '    if (!single) jobs=atoi(getenv("TEST_CPUS"));')
    edit("struct tree_job {", "static size_t taken,local_files,peak;\nstruct tree_job {")
    offered = "q->pending" if "size_t pending;" in text else "1"
    edit("    if (room) {", f"    if (!room) local_files+={offered};\n    if (room) {{")
    edit("        if (!n) {", """        if (q->active>=4 || !n || n>4 || n>q->count || q->count>64 ||
            (n>1 && q->count-n<3-q->active)) abort();
        taken+=n;
        if (q->active+1>peak) peak=q->active+1;
        if (!n) {""")
    edit("    int status=1;", r'''    if (!p->pool || p->pool->active || p->pool->count) abort();
    fprintf(stderr,"%d %zu %zu %zu\n",active,peak,taken,local_files);
    int status=1;''')
    return text


def validate(report):
    check(len(report["cases"]) == len(LIMITS) and report["script"] == digest(Path(__file__)),
          "stale worker test")
    for cpu, row in zip(LIMITS, report["cases"]):
        limit, threads, peak, taken, local = row
        check(cpu == limit and threads == min(4, max(1, cpu)) and 1 <= peak <= threads
              and taken > 0 and local >= 0 and taken + local == FILES + 1, "lost or extra job")
        if threads == 1:
            check(taken == 65, "local overflow not exercised")


def exercise(root):
    v = root / "build/verified"
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        d = Path(tmp)
        src = d / "src"
        shutil.copytree(v / "source", src)
        tree = src / "tree.h"
        report = dict(script=digest(Path(__file__)), source=digest(tree), cases=[])
        tree.write_text(instrument(tree.read_text()))
        run(d, "clang", *FLAGS, "-I" + str(v), "src/g3.c", "-pthread", "-o", "audit")
        report.update(binary=digest(d / "audit"), instrumented=digest(tree))
        for i in range(FILES):
            p = d / "tree" / ("dir " + str(i % 37))
            p.mkdir(parents=True, exist_ok=True)
            (p / str(i)).write_bytes(b"pub fn\npub fn\n" + b"x" * (61*i) + b"pub fn")
        env = dict(os.environ, LC_ALL="C")
        env.pop("RIPGREP_CONFIG_PATH", None)
        args = ["-n", "pub fn", "tree"]
        ref = subprocess.check_output(["rg", *args], cwd=d, env=env)
        for n in LIMITS:
            p = subprocess.run(["./audit", "--strict-fast", *args], cwd=d, check=True,
                               timeout=12, capture_output=True, env=dict(env, TEST_CPUS=str(n)))
            check(sorted(p.stdout.split(b"\n")) == sorted(ref.split(b"\n")), "wrong worker output")
            report["cases"].append([n, *map(int, p.stderr.split())])
        validate(report)
        save(root / "capacity.json", report)
        print("Conserved every job on all ten CPU-count controls")
