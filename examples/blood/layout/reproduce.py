"""Rebuild the recorded M4 executables and layout controls without retiming."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from diagnose import BLOOD, builds
from review import ARCHIVE, ROOT, build, check, digest, home, read

sys.path.insert(0, str(BLOOD))
from compact.review import workspace


def reproduce():
    root = build(ARCHIVE)
    frozen = read(ARCHIVE / "cli-freeze.json")
    for role in ("before", "after"):
        folder = home(root, role) / "build"
        for key, name in (("binaries", "cgrep"), ("receipts", "verified/verified"),
                          ("ledgers", "verified/source/inputs.sha256"),
                          ("generated", "verified/Search/checked.c")):
            check(digest(folder / name) == frozen[key][role], f"different {role} {key}")

    out = root / "controls"
    out.mkdir()
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        d = workspace(Path(tmp), False)
        subprocess.run(["make", "PRIOR_CLI=1", "HOST_CC=clang", "build/cgrep"],
                       env=dict(os.environ, CLEAN=str(ROOT / "build/clean")), cwd=d, check=True)
        previous = out / "previous"
        (d / "build/cgrep").rename(previous)
        _, actual = builds(home(root, "before"), previous, out)
    expected = read(ARCHIVE / "layout.json")
    for key in actual:
        check(actual[key] == expected[key], "different layout " + key)
    print("Matched the three CLIs, the paired verification records and all six placement controls.")
    print("Reproduction directory", root)


if __name__ == "__main__":
    reproduce()
