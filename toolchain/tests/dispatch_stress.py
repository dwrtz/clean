"""Exercise M13 with four independent FIFO owners sharing a real M12 map.

The clocks are synthetic. Only the operations, concurrent workers, mutexes
and native allocations are real. Timing distributions belong to bench13.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from core import frontend
import mutex

SOURCES = ("projects/table/unit.c", "runtime/allocator.c", "runtime/cmap.c",
           "runtime/batch.c", "runtime/dispatch.c", "table.h", "cmap.h", "batch.h",
           "dispatch.h", "tests/dispatch_stress.c", "tests/dispatch_stress.py")
COMMON = ["-std=c17", "-fno-lto", "-Wall", "-Wextra", "-Werror"]
WRAP = ["-DAUDIT", "-Wl,--wrap=cm_batch", "-Wl,--wrap=cl_alloc"]
SAN = ["-O1", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
ENV = {k:v for k,v in os.environ.items() if k not in {
    "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "CCC_OVERRIDE_OPTIONS",
    "COMPILER_PATH", "GCC_EXEC_PREFIX"}}
# LeakSanitizer cannot run reliably on this traced host.
ENV.update(ASAN_OPTIONS="detect_leaks=0", TSAN_OPTIONS="halt_on_error=1",
           UBSAN_OPTIONS="halt_on_error=1")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def exercise(tmp):
    def run(*args):
        return subprocess.run(args, cwd=tmp, env=ENV, check=True, timeout=90,
                              stdout=subprocess.PIPE).stdout

    for name in SOURCES:
        (tmp/name).parent.mkdir(exist_ok=True, parents=True)
        (tmp/name).write_bytes((ROOT/name).read_bytes())
    objects = ["unit.o", "allocator.o", "batch.o", "dispatch.o"]
    base = ROOT/"evidence/batch"
    receipt = json.loads((base/"receipt.json").read_bytes())
    for name in objects[:-1]:
        obj = base/name
        if digest(obj) != receipt["artifacts"][name]:
            raise ValueError("M12 receipt mismatch for "+name)
        (tmp/name).write_bytes(obj.read_bytes())

    def compile_dispatch(extra):
        run(frontend.CLANG, *mutex.CC, *extra, "-c", "runtime/dispatch.c", "-o", "dispatch.o")

    compile_dispatch([])
    artifacts = {name:digest(tmp/name) for name in objects}
    archive = ROOT/"evidence/dispatch/dispatch.o"
    if archive.exists() and digest(archive) != artifacts["dispatch.o"]:
        raise ValueError("M13 dispatch object differs from archived copy")

    def check(extra):
        def test(flags):
            run("gcc", *COMMON, "-I.", "-pthread", "-no-pie", *extra, *flags,
                "tests/dispatch_stress.c", *objects, "-o", "stress")
            return json.loads(run("./stress"))

        trace = test([])
        if trace != test(WRAP):
            raise ValueError("wrapped calls changed the owner trace")
        if (trace["maps"], trace["owners_joined"], trace["items"]) != (64,256,273408):
            raise ValueError("incomplete owner trace")
        return trace

    trace = check(["-O2"])
    sanitizers = ["address,undefined", "thread"]
    for sanitizer in sanitizers:
        extra = [*SAN, "-fsanitize="+sanitizer]
        run(frontend.CLANG, *frontend.FLAGS, *extra,
            "-c", "projects/table/unit.c", "-o", "unit.o")
        run(frontend.CLANG, frontend.FLAGS[0], *COMMON, *extra,
            "-c", "runtime/allocator.c", "-o", "allocator.o")
        run(frontend.CLANG, *mutex.CC, *extra, "-c", "runtime/batch.c", "-o", "batch.o")
        compile_dispatch(extra)
        if check(extra) != trace:
            raise ValueError(sanitizer+" owner trace changed")
    return dict(status="pass", trace=trace, builds=6, leak_sanitizer=False,
                forced_four_way_overlaps_per_audit=trace["maps"],
                growth_allocation_denials_per_audit=2,
                sanitizers_matched=sanitizers, artifacts=artifacts,
                sources={name:digest(tmp/name) for name in SOURCES})


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        print(json.dumps(exercise(Path(folder)), sort_keys=True))
