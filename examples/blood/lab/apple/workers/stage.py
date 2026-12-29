"""Check the screen winner and build it through cgrep's public project verifier."""
import json
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.dont_write_bytecode = True
from screen import (BLOOD, BUILD, HERE, NAMES, ROOT, SRC, check, digest, inputs,
                    production, proposal, run, save, score)

ARCHIVE = HERE / "results"


def read(path):
    return json.loads(path.read_text())


def select(out, runner, local):
    info = read(out / "screen-freeze.json")
    result = read(out / "screen.json")
    check(info["generator"] == inputs(), "changed screen inputs")
    check(result["freeze"] == digest(out / "screen-freeze.json"), "changed screen freeze")
    check(sorted(info["order"]) == sorted(NAMES), "missing candidate")
    if local:
        check(all(info[k] == v for k, v in production().items()) and
              digest(runner) == info["runner"], "screen toolchain changed")
        for n, meta in info["binaries"].items():
            check(digest(out / n) == meta["binary"] and
                  digest(out / ("src-" + n) / "build/verified/source/tree.h") == meta["source"],
                  "changed candidate " + n)
    scores = {n: score(runner, "screen", out / (n + ".csv")) for n in NAMES}
    winner = max(NAMES, key=lambda n: scores[n]["wall"])
    check(result["scores"] == scores and result["selected"] == winner, "wrong finalist")
    return info, winner


def model():
    return {file: digest(HERE / file) for file in ("model.clean", "WorkQueue.lean", "stage.py")}


def checked(d, info, name):
    verified = d / "build/verified"
    src = verified / "source"
    run(d, "sha256sum", "--quiet", "-c", "build/verified/checkout.sha256")
    run(src, "sha256sum", "--quiet", "-c", "inputs.sha256")
    check(digest(src / "tree.h") == info["binaries"][name]["source"], "different tree source")
    check(digest(src / "WorkQueue.lean") == model()["WorkQueue.lean"], "different model")
    check(digest(verified / "Search/checked.c") == digest(SRC.parent / "Search/checked.c"),
          "changed generated C")
    shared = {p.name: digest(p) for p in SRC.iterdir() if p.name not in ("tree.h", "inputs.sha256")}
    shared["tree.h"] = info["binaries"][name]["source"]
    shared["WorkQueue.lean"] = model()["WorkQueue.lean"]
    check(shared == {p.name: digest(p) for p in src.iterdir() if p.name != "inputs.sha256"},
          "unrelated change to verified source")
    check(digest(d / "build/cgrep") == info["binaries"][name]["binary"], "different executable")
    return dict(source=digest(src / "inputs.sha256"), receipt=digest(verified / "verified"),
                generated=digest(verified / "Search/checked.c"), model=model(),
                audit=digest(verified / "WorkQueue.log"), binary=digest(d / "build/cgrep"))


def build(out, root):
    local = out != ARCHIVE
    runner = out / "runner" if local else BUILD / "tune-replay"
    info, name = select(out, runner, local)
    d = root / "examples/blood"
    d.mkdir(parents=True)
    (root / "toolchain").symlink_to(ROOT / "toolchain")
    for pattern in ("*.c", "*.h", "*.lean", "*.clean", "verify.sh", "Makefile", "tune/build.sh",
                    "tune/defaults", "five/*.h", "adaptive/router.h", "compact/first_reverse.h"):
        for p in BLOOD.glob(pattern):
            target = d / p.relative_to(BLOOD)
            target.parent.mkdir(exist_ok=True)
            shutil.copyfile(p, target)
    proposal(d, name)
    shutil.copyfile(HERE / "WorkQueue.lean", d / "WorkQueue.lean")
    with (d / "project.clean").open("a") as recipe:
        recipe.write("\n" + (HERE / "model.clean").read_text())
    clean = "CLEAN=" + str(ROOT / "build/clean")
    start = time.monotonic()
    with (root / "proof.log").open("w") as log:
        run(d, "make", clean, "verify", stdout=log, stderr=subprocess.STDOUT)
    elapsed = time.monotonic() - start
    run(d, "make", clean, "build/cgrep")
    snapshot = checked(d, info, name)
    save(root / "checked.json", dict(name=name, snapshot=snapshot, proof_seconds=elapsed,
                                     proof_log=digest(root / "proof.log")))
    print("Verified CLI in", d / "build/cgrep")


if __name__ == "__main__":
    folder = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ARCHIVE
    root = folder / "trial" if folder != ARCHIVE else Path(tempfile.mkdtemp(dir=BUILD))
    build(folder, root)
