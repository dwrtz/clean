"""Run identical native traces on original objects and a separate sanitizer build."""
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

SAN = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
ENV = {k:v for k,v in os.environ.items() if k not in {
    "CPATH","C_INCLUDE_PATH","CPLUS_INCLUDE_PATH","CCC_OVERRIDE_OPTIONS","COMPILER_PATH","GCC_EXEC_PREFIX"}}
ENV["ASAN_OPTIONS"] = "detect_leaks=0"


def stress(tmp):
    def run(*cmd):
        return subprocess.run(cmd, cwd=tmp, env=ENV, stdout=subprocess.PIPE,
                              timeout=60, check=True).stdout

    projects = {}
    for name in ("bag", "dual"):
        (tmp/"unit.c").write_bytes((ROOT/"projects"/name/"unit.c").read_bytes())
        cc = [frontend.CLANG, *frontend.FLAGS, "-c", "unit.c"]
        run(*cc, "-o", "unit.o")
        supplied = ROOT/"evidence"/name/"unit.o"
        fresh = (tmp/"unit.o").read_bytes()
        origin = "evidence" if supplied.exists() else "fresh"
        obj = supplied.read_bytes() if origin == "evidence" else fresh
        if obj != fresh:
            raise ValueError(f"{name} optimized object differs from verified source build")
        (tmp/(name+".o")).write_bytes(obj)
        run(*cc, *SAN, "-O1", "-o", name+".san.o")
        projects[name] = dict(origin=origin, sha256=sha256(obj).hexdigest())

    def trace(suffix, flags):
        run("gcc", "-std=c17", "-Wall", "-Wextra", "-Werror", "-fno-lto", "-no-pie",
            *flags, str(ROOT/"tests/stress.c"), *(k+suffix for k in projects), "-o", "stress")
        return json.loads(run("./stress"))

    stats = trace(".o", ["-O2"])
    if stats["status"] != "pass" or trace(".san.o", ["-O1", *SAN]) != stats:
        raise ValueError("sanitizer and optimized traces differ")
    return dict(stats, objects=projects, asan_ubsan=True, leak_sanitizer=False)


if __name__ == "__main__":
    with TemporaryDirectory() as d:
        print(json.dumps(stress(Path(d)), sort_keys=True))
