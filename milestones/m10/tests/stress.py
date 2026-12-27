"""Check production and forced-failure traces against fresh native builds."""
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

COMMON = ["-std=c17", "-fno-lto", "-pthread", "-Wall", "-Wextra", "-Werror"]
LAUNCH = [frontend.FLAGS[0], *COMMON, "-O3"]
WRAP = ["-Wl,--wrap="+fn for fn in ("pthread_create","pthread_join","clip_chunk","malloc","free")]
SAN = ["-O1", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
ENV = {k:v for k,v in os.environ.items() if k not in {
    "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "CCC_OVERRIDE_OPTIONS",
    "COMPILER_PATH", "GCC_EXEC_PREFIX"}}
# LeakSanitizer cannot inspect this host's traced threads. The wrappers
# check allocation identity and exactly paired frees after all joins.
ENV.update(ASAN_OPTIONS="detect_leaks=0", TSAN_OPTIONS="halt_on_error=1",
           UBSAN_OPTIONS="halt_on_error=1")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def exercise(tmp):
    def run(*args):
        return subprocess.run(args, cwd=tmp, env=ENV, stdout=subprocess.PIPE,
                              timeout=120, check=True).stdout

    for rel in ("tests/stress.c", "parallel_clip.h", "projects/clip/unit.c", "runtime/fork.c.in"):
        (tmp/Path(rel).name).write_bytes((ROOT/rel).read_bytes())
    launcher = ((tmp/"fork.c.in").read_bytes().replace(b"@ENTRY@",b"parallel_clip")
                .replace(b"@WORKER@",b"clip_chunk"))
    (tmp/"launcher.c").write_bytes(launcher)

    def build(extra):
        run(frontend.CLANG,*frontend.FLAGS,*extra,"-c","unit.c","-o","unit.o")
        run(frontend.CLANG,*LAUNCH,*extra,"-c","launcher.c","-o","launcher.o")

    build([])
    evidence = ROOT/"evidence/clip"
    artifacts = {}
    if evidence.exists():
        receipt = json.loads((evidence/"receipt.json").read_bytes())
        if receipt["inputs"]["unit.c"] != digest(tmp/"unit.c"):
            raise ValueError("source drift")
    for file in ("unit.o","launcher.o","launcher.c"):
        path = tmp/file
        artifacts[file] = digest(path)
        if evidence.exists():
            if (evidence/file).read_bytes()!=path.read_bytes() or receipt["artifacts"][file]!=artifacts[file]:
                raise ValueError("launcher or worker mismatch: "+file)
            path.write_bytes((evidence/file).read_bytes())

    def traces(extra):
        result = {}
        for label,flags in [("production",[]),("audit",["-DAUDIT",*WRAP])]:
            run("gcc",*COMMON,"-no-pie",*extra,*flags,"stress.c","unit.o","launcher.o","-o",label)
            result[label] = json.loads(run("./"+label))
        if result["production"]["ordinary"] != result["audit"]["ordinary"]:
            raise ValueError("wrapped ordinary calls differ from unwrapped production")
        return result["audit"]

    base = traces(["-O2"])
    matched = []
    for name in ("address,undefined", "thread"):
        flags = [*SAN,"-fsanitize="+name]
        build(flags)
        if traces(flags) != base:
            raise ValueError(name+" traces differ from the production and audit runs")
        matched.append(name)

    return dict(status="pass", trace=base, checked_receipt=evidence.exists(),
                artifacts=artifacts, sanitizers_matched=matched, leak_sanitizer=False,
                sources={name:digest(tmp/name) for name in
                         ("unit.c","fork.c.in","parallel_clip.h","stress.c")})


if __name__ == "__main__":
    with TemporaryDirectory() as path:
        print(json.dumps(exercise(Path(path)),sort_keys=True))
