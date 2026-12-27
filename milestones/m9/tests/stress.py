"""Compare exact C objects and instrumented builds on deterministic stateful traces."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from core import frontend

SAN = ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
ENV = {k:v for k,v in os.environ.items() if k not in {
    "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "CCC_OVERRIDE_OPTIONS", "COMPILER_PATH", "GCC_EXEC_PREFIX"}}
# LeakSanitizer cannot inspect threads on the reference host. The tracking
# trace checks the full allocation ledger and final teardown directly.
ENV["ASAN_OPTIONS"] = "detect_leaks=0"


def exercise(tmp):
    def run(*cmd):
        return subprocess.run(cmd, cwd=tmp, env=ENV, stdout=subprocess.PIPE,
                              timeout=60, check=True).stdout

    for src in ("projects/table/unit.c", "runtime/allocator.c", "runtime/tracking.c", "tests/stress.c"):
        (tmp/Path(src).name).write_bytes((ROOT/src).read_bytes())
    cc = [frontend.CLANG, *frontend.FLAGS, "-c", "unit.c"]
    run(*cc, "-o", "unit.o")
    run(frontend.CLANG, frontend.FLAGS[0], "-std=c17", "-O3", "-fno-lto", "-Wall", "-Wextra",
        "-Werror", "-c", "allocator.c", "-o", "allocator.o")
    objects = {}
    receipt_path = ROOT/"evidence/table/receipt.json"
    if receipt_path.exists():
        receipt = json.loads(receipt_path.read_bytes())
        if receipt["inputs"]["unit.c"] != sha256((tmp/"unit.c").read_bytes()).hexdigest():
            raise ValueError("table receipt source mismatch")
    for name in ("unit.o", "allocator.o"):
        supplied = ROOT/"evidence"/"table"/name
        fresh = (tmp/name).read_bytes()
        origin = "evidence" if supplied.exists() else "fresh"
        data = supplied.read_bytes() if origin == "evidence" else fresh
        if data != fresh:
            raise ValueError(f"table/{name} differs from the current source build")
        if receipt_path.exists() and (origin != "evidence" or
                                     receipt["artifacts"][name] != sha256(data).hexdigest()):
            raise ValueError("table receipt object mismatch")
        (tmp/name).write_bytes(data)
        objects[name] = dict(origin=origin, sha256=sha256(data).hexdigest())

    def trace(mode, tracked, sanitizer):
        name = "table_"+mode
        run("gcc", "-std=c17", "-Wall", "-Wextra", "-Werror", "-fno-lto", "-no-pie",
            *(SAN if sanitizer else ["-O2"]), "stress.c",
            "instrumented.o" if sanitizer else "unit.o",
            *(["-DTRACK", "tracking.c"] if tracked else ["allocator.c" if sanitizer else "allocator.o"]), "-o", name)
        return json.loads(run("./"+name))

    tracked = trace("tracked", True, False)
    production = trace("production", False, False)
    run(*cc, *SAN, "-o", "instrumented.o")
    if trace("san", True, True) != tracked or trace("san_prod", False, True) != production:
        raise ValueError("sanitizer trace differs")
    ordinary = tracked.copy()
    ledger = ordinary.pop("tracking")
    if not 0 < ledger["denied_first"] == ledger["denied_second"] == tracked["growths"]:
        raise ValueError("missing forced denials")
    ordinary["calls"] -= ledger["denied_first"] + ledger["denied_second"]
    if production != ordinary:
        raise ValueError("production trace differs")
    sources = {name:sha256((tmp/name).read_bytes()).hexdigest() for name in
               ("unit.c","allocator.c","tracking.c","stress.c")}
    return dict(objects=objects, tracked=tracked, production=production, asan_ubsan_match=True,
                sanitized_modes=["tracked","production"], sources=sources)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        result = exercise(Path(tmp))
    print(json.dumps(dict(status="pass", leak_sanitizer=False, table=result), sort_keys=True))
