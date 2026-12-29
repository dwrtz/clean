"""Force an empty queue while the producer is alive and exercise local overflow."""
import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from screen import BLOOD, FLAGS, check, digest, run, save


def instrument(src, variant):
    text = src.read_text()

    def add(old, new):
        nonlocal text
        check(text.count(old) == 1, "changed test site: " + old)
        text = text.replace(old, new)

    # All observations and the rendezvous use the queue's own mutex.
    # Use a separate condition to avoid stealing a real publication.
    add("struct tree_job {", """static int observed,early,late,full,claimed;
static pthread_cond_t parked=PTHREAD_COND_INITIALIZER;
struct tree_job {""")
    add("    if (room) {", """    if (!room) ++full;
    if (room && early) ++late;
    if (room) {""")
    add("        if (!q->count) {", """        if (!q->count) {
            if (q->active) ++early;""")
    if variant == "saturated":
        # Simulate no additional threads available. A wide root must
        # drain locally before it can consume its own queued entries.
        add("if (!single) jobs=(int)sysconf(_SC_NPROCESSORS_ONLN);",
            "if (!single) jobs=1;")
        add("static pthread_cond_t parked=PTHREAD_COND_INITIALIZER;", "")
    else:
        add("        while (!q->count && q->active) {", """        if (!q->count && q->active) {
            ++observed;
            pthread_cond_signal(&parked);
        }
        while (!q->count && q->active) {""")
        add("        ++q->active;", """        ++q->active;
        if (root_fd>=0)
            while (!observed) pthread_cond_wait(&parked,&q->lock);""")
        if variant == "retire":
            add("while (!q->count && q->active) {", "while (0) {")
    add("        int root_fd=q->root_fd;", """        claimed+=(int)n;
        int root_fd=q->root_fd;""")
    add("            pthread_cond_destroy(&q.ready);", r'''            fprintf(stderr,"%d,%d,%d,%d,%d,%zu,%zu\n",observed,early,late,full,claimed,q.count,q.active);
            pthread_cond_destroy(&q.ready);''')
    src.write_text(text)


def verify(binary, root, expected):
    cmd = [binary, "--strict-fast", "-n", "pub fn", root]
    proc = subprocess.run(cmd, capture_output=True, check=True, timeout=10)
    check(sorted(proc.stdout.split(b"\n")) == expected, "lost or duplicated rows")
    return proc.stderr


def exercise(trial, tsan):
    verified = trial / "build/verified"
    source = verified / "source"
    run(source, "sha256sum", "--quiet", "-c", "inputs.sha256")
    check((verified / "verified").is_file(), "missing project verification")
    with tempfile.TemporaryDirectory(dir=trial / "build") as tmp:
        d = Path(tmp)
        home = d / "src"
        shutil.copytree(source, home)
        path = d / "narrow/only/child"
        path.mkdir(parents=True)
        (path / "file").write_text("pub fn\n")
        narrow = d / "narrow"
        wide = d / "wide"
        # More directories than slots, many flat files, sparse and long
        # matches, deeply nested paths and final unterminated lines.
        for i in range(101):
            parent = wide / f"part {i}" / "nested" / "leaf"
            parent.mkdir(parents=True)
            (parent / "file").write_bytes(b"pub fn\n" + b"x" * (i*1133) + b"pub fn end")
            (wide / f"file {i}").write_text("no\npub fn one\npub fn one\n")
        env = dict(os.environ, LC_ALL="C")
        env.pop("RIPGREP_CONFIG_PATH", None)
        expected = {p: sorted(subprocess.check_output(["rg", "-n", "pub fn", p],
                                                       env=env).split(b"\n")) for p in (narrow, wide)}

        def compile_variant(name, flags):
            binary = d / name
            run(d, "clang", *FLAGS, "-I" + str(verified), *flags, "src/g3.c", "-pthread", "-o", binary)
            return binary

        if tsan:
            binary = compile_variant("tsan", ["-O1", "-g", "-fsanitize=thread"])
            for _ in range(5):
                check(not verify(binary, wide, expected[wide]), "ThreadSanitizer reported a problem")
            print("ThreadSanitizer passed five concurrent walks")
            return
        results = {}
        for variant in ("retire", "wait", "saturated"):
            shutil.copyfile(source / "tree.h", home / "tree.h")
            instrument(home / "tree.h", variant)
            binary = compile_variant(variant, [])
            root = wide if variant == "saturated" else narrow
            obs, early, late, full, claimed, left, busy = map(int, verify(binary, root, expected[root]).split(b","))
            check(left == busy == 0, "queue not drained")
            if variant == "saturated":
                check(full > 0 and claimed > 64 and early == late == 0, "no overflow exercise")
            else:
                check(obs > 0 and claimed >= 3, "no forced late publication")
                check(early > 0 and late > 0 if variant == "retire" else early == late == 0,
                      "unexpected retirement behavior")
            results[variant] = dict(observed=obs, early=early, late=late, full=full, claimed=claimed)
            print(variant, results[variant], flush=True)
        binary = trial / "build/cgrep"
        for _ in range(24):
            check(not verify(binary, wide, expected[wide]), "unexpected diagnostic in timed build")
        print("24 ordinary concurrent walks matched rg")
        run(BLOOD, "sh", "test-grep.sh", binary)
        run(BLOOD, "sh", "test-tree.sh", binary)
        run(trial, "sh", "tune/build.sh", "cgrep", "3-san", d / "san")
        run(BLOOD, "sh", "test-tree.sh", d / "san")
        check(not verify(d / "san", wide, expected[wide]), "sanitizer diagnostic")
        save(trial / "build/stress.json", dict(results=results, binary=digest(binary),
             source=digest(source / "tree.h"), script=digest(Path(__file__)),
             tests={f: digest(BLOOD / f) for f in ("test-tree.sh", "test-grep.sh")}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--tsan", action="store_true")
    args = parser.parse_args()
    exercise(args.cli.resolve().parents[1], args.tsan)
