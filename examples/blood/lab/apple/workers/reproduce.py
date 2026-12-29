"""Reverify the archived CLI in a private directory and repeat native checks."""
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from screen import BUILD, SRC, check, digest
from stage import ARCHIVE, build, read
from stress import exercise


def main():
    freeze = read(ARCHIVE / "holdout/freeze.json")
    check(digest(BUILD / "cgrep") == freeze["binaries"]["stock"]
          and digest(SRC / "inputs.sha256") == digest(ARCHIVE / "production.sha256"),
          "production executable or source differs")
    folder = Path(tempfile.mkdtemp(prefix="reproduced.", dir=BUILD))
    print("Rebuilding in", folder, flush=True)
    build(ARCHIVE, folder)
    proof = read(folder / "checked.json")
    check(proof["snapshot"] == freeze["proof"]["snapshot"], "verification snapshot differs")
    print("Matched both CLIs, proof inputs, receipt, generated C and audit", flush=True)
    trial = folder / "examples/blood"
    exercise(trial, tsan=False)
    exercise(trial, tsan=True)


if __name__ == "__main__":
    main()
