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
ENV["ASAN_OPTIONS"] = "detect_leaks=0"


def exercise(tmp, project):
    def run(*cmd):
        return subprocess.run(cmd, cwd=tmp, env=ENV, stdout=subprocess.PIPE,
                              timeout=60, check=True).stdout

    for src in ("projects/"+project+"/unit.c", "runtime/allocator.c", "runtime/tracking.c", "tests/stress.c"):
        (tmp/Path(src).name).write_bytes((ROOT/src).read_bytes())
    cc = [frontend.CLANG, *frontend.FLAGS, "-c", "unit.c"]
    run(*cc, "-o", "unit.o")
    run(frontend.CLANG, frontend.FLAGS[0], "-std=c17", "-O3", "-fno-lto", "-Wall", "-Wextra",
        "-Werror", "-c", "allocator.c", "-o", "allocator.o")
    objects = {}
    for name in ("unit.o", "allocator.o"):
        supplied = ROOT/"evidence"/project/name
        fresh = (tmp/name).read_bytes()
        origin = "evidence" if supplied.exists() else "fresh"
        data = supplied.read_bytes() if origin == "evidence" else fresh
        if data != fresh:
            raise ValueError(f"{project}/{name} differs from the current source build")
        (tmp/name).write_bytes(data)
        objects[name] = dict(origin=origin, sha256=sha256(data).hexdigest())

    def trace(mode, tracked, sanitizer):
        name = project+"_"+mode
        run("gcc", "-std=c17", "-Wall", "-Wextra", "-Werror", "-fno-lto", "-no-pie",
            "-D"+project.upper(), *(SAN if sanitizer else ["-O2"]), "stress.c",
            "instrumented.o" if sanitizer else "unit.o",
            *(["-DTRACK", "tracking.c"] if tracked else ["allocator.o"]), "-o", name)
        return json.loads(run("./"+name))

    tracked = trace("tracked", True, False)
    production = trace("production", False, False)
    run(*cc, *SAN, "-o", "instrumented.o")
    if trace("san", True, True) != tracked or not tracked["injected"]:
        raise ValueError(f"{project} sanitizer trace differs or no failures injected")
    ordinary = dict(tracked, injected=0, calls=tracked["calls"]-tracked["injected"])
    if production != ordinary:
        raise ValueError(f"{project} production trace differs")
    return dict(objects=objects, tracked=tracked, production=production, asan_ubsan_match=True)


if __name__ == "__main__":
    results = {}
    for project in ("stack", "counters", "loop"):
        with TemporaryDirectory() as tmp:
            results[project] = exercise(Path(tmp), project)
    print(json.dumps(dict(status="pass", leak_sanitizer=False, **results), sort_keys=True))
