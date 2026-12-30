"""Additional release check on the two captured headers from the timed pair."""
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.dont_write_bytecode = True
import compiler as cc
from compiler import HERE, BUILD, check, digest, read, run, save

MODULES = ("QuerySpec.lean", "QuerySource.lean", "QueryProof.lean", "StreamSpec.lean", "StreamProof.lean")
CAPTURE = ("QueryG.h", "QueryJ.h", "QueryAgent.lean")


def spec(src):
    pins, tail = (HERE / "stream.clean").read_text().split("\n\n", 1)
    manifest = digest(src / "inputs.sha256")
    return (f"manifest {manifest} inputs.sha256\n{pins}\n" +
            (HERE / "contract.clean").read_text() + "\n" + tail)


def inspect(root, captured):
    verified = root / "out"
    check((verified / "verified").read_text().strip() == "5 checked units and modules", "stream receipt")
    src = verified / "source"
    run(src, "sha256sum", "--quiet", "--strict", "-c", "inputs.sha256")
    check((root / "src/run.clean").read_text() == spec(src), "changed stream project")
    for n in MODULES:
        check(digest(HERE / n) == digest(src / n), "changed release proof")
    for n in CAPTURE:
        check(digest(captured / n) == digest(src / n), "release headers differ from measured build")
    return {p:digest(root / p) for p in ("out/StreamProof.log", "out/source/inputs.sha256",
                                          "src/run.clean", "proof.txt")}


def prove(root, captured):
    src = root / "src"
    src.mkdir(parents=True)
    for name in MODULES:
        shutil.copyfile(HERE / name, src / name)
    for name in CAPTURE:
        shutil.copyfile(captured / name, src / name)
    cc.project(src, False)
    (src / "run.clean").write_text(spec(src))
    start = time.monotonic()
    with (root / "proof.txt").open("x") as log:
        run(root, cc.race.VERIFY, "verify", "src/run.clean", root / "out",
            stdout=log, stderr=subprocess.STDOUT)
    elapsed = time.monotonic()-start
    print(f"Verified LF cursor and NEON packing in {elapsed:.3f} s", flush=True)
    return inspect(root, captured)


if __name__ == "__main__":
    folder = Path(tempfile.mkdtemp(dir=BUILD, prefix="stream-proof."))
    print("Additional proof in", folder, flush=True)
    prove(folder, HERE / "results/final/src")
