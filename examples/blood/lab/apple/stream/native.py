"""Native checks beyond the scalar arithmetic and the abstract queue proof."""
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from screen import BLOOD, FLAGS, check, digest, run, save
from stress import instrument, verify


def exercise(root, name):
    b = root / "build"
    v = b / "verified"
    binary = b / "cgrep"
    results = {}
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        d = Path(tmp)
        src = d / "src"
        shutil.copytree(v / "source", src)
        original = v / "source/tree.h"
        narrow = d / "narrow"
        parent = narrow / "only/child"
        parent.mkdir(parents=True)
        for i in range(5):
            (parent / str(i)).write_text("pub fn\n")
        wide = d / "wide"
        # The 257th nonempty directory must work without a duplicate fd.
        for i in range(269):
            path = wide / f"dir {i}" / "child"
            path.mkdir(parents=True)
            (path / "source").write_bytes(b"pub fn\n" + b"x" * (i*317) + b"pub fn end")
        for i in range(34):
            (wide / f"flat {i}").write_text("pub fn same\npub fn same\n")
        env = dict(os.environ, LC_ALL="C")
        env.pop("RIPGREP_CONFIG_PATH", None)

        def oracle(tree):
            return sorted(subprocess.check_output(["rg", "-n", "pub fn", tree], env=env).split(b"\n"))

        expected = {t: oracle(t) for t in (wide, narrow)}

        def compile_test(mode, flags=()):
            run(d, "clang", *FLAGS, "-I" + str(v), *flags, "src/g3.c", "-pthread", "-o", mode)
            return d / mode

        for mode in ("retire", "wait", "saturated"):
            shutil.copyfile(original, src / "tree.h")
            instrument(src / "tree.h", mode)
            t = wide if mode == "saturated" else narrow
            data = verify(compile_test(mode), t, expected[t])
            observed, early, late, full, claimed, left, busy = map(int, data.split(b","))
            check(left == busy == 0, "queue still live")
            if mode == "saturated":
                check(early == late == 0 and claimed == 65 and full > 0, "missing full-ring fallback")
            else:
                check(observed and claimed == 6, "missing pending files")
                check(early and late if mode == "retire" else early == late == 0, "retirement error")
            results[mode] = dict(observed=observed, early=early, late=late, full=full, claimed=claimed)
            print(mode, results[mode], flush=True)

        # Exact small sizes exercise every possible final publication.
        tail = d / "tail"
        tail.mkdir()
        for i in range(9):
            (tail / str(i)).write_bytes(b"pub fn")
            check(not verify(binary, tail, oracle(tail)), "incomplete final batch")
        for _ in range(24):
            check(not verify(binary, wide, expected[wide]), "unexpected diagnostic")
        for script in ("test-grep.sh", "test-tree.sh"):
            run(BLOOD, "sh", script, binary)
        shutil.copyfile(original, src / "tree.h")
        san = compile_test("san", ["-O1", "-g", "-fsanitize=address,undefined",
                                    "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"])
        run(BLOOD, "sh", "test-tree.sh", san)
        check(not verify(san, wide, expected[wide]), "sanitizer diagnostic")
        tsan = compile_test("tsan", ["-O1", "-g", "-fsanitize=thread"])
        for _ in range(5):
            check(not verify(tsan, wide, expected[wide]), "thread sanitizer diagnostic")
        # A failure discovered after publishing must not leak partial stdout.
        (wide / "bad").write_bytes(b"pub fn\n\x00bad")
        for tool in (binary, san):
            p = subprocess.run([tool, "--strict-fast", "-n", "pub fn", wide],
                               timeout=10, capture_output=True)
            check(p.returncode == 2 and not p.stdout and b"outside fast profile" in p.stderr,
                  "failed scan leaked results")
        save(root / "stress.json", dict(name=name, binary=digest(binary), source=digest(original),
             script=digest(Path(__file__)), results=results, regular=24, tsan=5, remainder=9,
             sanitize=digest(san), thread_sanitize=digest(tsan)))
        print("Matched rg on 9 tail cases, 24 ordinary and 5 TSan walks. ASan/UBSan and late rejection passed.")
