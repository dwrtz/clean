"""Exercise the production M17 object and separate builds with test-only hooks.

The legacy M15 concurrency and M13 dispatcher clients run unmodified. All
allocation failures and exact released block checks use ld --wrap. The
instruction audit is a regression test for the pinned target only.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from core import frontend
from clv import require
import mutex

SOURCES = ("runtime/segmented_map.c","runtime/dispatch.c","segmented_map.h",
           "epoch_map.h","batch.h","cmap.h","dispatch.h","tests/segmented_stress.c",
           "tests/segmented_stress.py","tests/dispatch_stress.c","tests/epoch_stress.c")
BASE = ["-std=c17","-Wall","-Wextra","-Werror","-fno-lto","-pthread","-I.","-no-pie"]
WRAP = ["-Wl,--wrap="+sym for sym in (
    "malloc","calloc","aligned_alloc","free","pthread_mutex_init","pthread_mutex_destroy",
    "pthread_mutex_lock","pthread_mutex_unlock")]
ENV = {k:v for k,v in os.environ.items() if k not in
       {"CPATH","C_INCLUDE_PATH","CPLUS_INCLUDE_PATH","CCC_OVERRIDE_OPTIONS",
        "COMPILER_PATH","GCC_EXEC_PREFIX","LIBRARY_PATH"}}
ENV.update(ASAN_OPTIONS="detect_leaks=0",TSAN_OPTIONS="halt_on_error=1",
           UBSAN_OPTIONS="halt_on_error=1",LC_ALL="C")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def exercise(tmp):
    def run(*args):
        return subprocess.run(args,cwd=tmp,env=ENV,check=True,timeout=90,
                              stdout=subprocess.PIPE).stdout

    for n in SOURCES:
        (tmp/n).parent.mkdir(parents=True,exist_ok=True)
        (tmp/n).write_bytes((ROOT/n).read_bytes())

    def build(flags):
        for stem in ("segmented_map","dispatch"):
            run(frontend.CLANG,*mutex.CC,*flags,"-c","runtime/"+stem+".c","-o",stem+".o")
        run(frontend.CLANG,*mutex.CC,*flags,"-DCM_TEST_HOOKS","-c",
            "runtime/segmented_map.c","-o","hooked.o")

    def run_suite(extra):
        def check(source,provider="segmented_map.o",flags=()):
            run("gcc",*BASE,*extra,*flags,"tests/"+source+".c",provider,"dispatch.o","-o","stress")
            return json.loads(run("./stress"))
        normal = check("epoch_stress")
        require(normal==json.loads((ROOT/"evidence/epoch-stress.json").read_bytes())["trace"]["ordinary"],
                "M15 concurrency trace changed")
        client = check("dispatch_stress")
        require(client==json.loads((ROOT/"evidence/dispatch-stress.json").read_bytes())["trace"],
                "M13 dispatch behavior changed")
        audit = check("segmented_stress",flags=WRAP)
        hooks = check("segmented_stress","hooked.o",[*WRAP,"-DCM_TEST_HOOKS"])
        require(all(hooks[k]==v for k,v in audit.items() if k!="audit"),"instrumented results changed")
        require(hooks["pauses"]==19 and hooks["reads_while_locked"]==16384 and
                hooks["extra_hook_denials"]==2 and hooks["ordered_releases"]==5 and
                hooks["delayed_resizes"]==9 and audit["teardowns"]==538 and
                audit["partial_teardowns"]==136 and audit["collision_keys"]==2048 and
                audit["crossing_keys"]==128 and audit["allocation_denials"]==159 and
                audit["directory_faults"]==12 and audit["segment_faults"]==69 and
                audit["init_denials"]==9 and hooks["measured_work"]["mirrored_inserts"]==116 and
                hooks["measured_work"]["mirrored_overwrites"]==128,"incomplete migration tests")
        return dict(ordinary=normal,audited=audit,hooked=hooks,dispatch=client)

    build([])
    artifacts = {n:digest(tmp/n) for n in ("segmented_map.o","dispatch.o")}
    for folder,name in [("dispatch","dispatch.o"),("segmented","segmented_map.o")]:
        file = ROOT/"evidence"/folder/name
        if folder=="dispatch" or file.exists():
            require(digest(file)==artifacts[name],"object mismatch for "+name)
    code = run("objdump","-d","--disassemble=cm_lookup","segmented_map.o").decode()
    require("<cm_lookup>:" in code and re.search(r"\bret[q]?\b",code) and
            not re.search(r"\b(callq?|lock|cmpxchg\w*|xchg\w*|xadd\w*|[mls]fence|syscall)\b",code),
            "unexpected read instruction")
    trace = run_suite(["-O2"])
    data=re.findall(r'^const TRACE=(.*);$',(ROOT/"Segments.html").read_text(),re.MULTILINE)
    require(len(data)==1 and json.loads(data[0])==trace["hooked"]["timeline"],
            "migration viewer disagrees with instrumented C")
    sanitizers = ["address,undefined","thread"]
    for mode in sanitizers:
        extra=["-O1","-fno-omit-frame-pointer","-fno-sanitize-recover=all","-fsanitize="+mode]
        build(extra)
        require(trace==run_suite(extra),mode+" changed the results")
    return dict(status="pass",trace=trace,artifacts=artifacts,
                sources={name:digest(tmp/name) for name in SOURCES},
                manual_lookup_disassembly_checked=True,executables=12,
                sanitizers_matched=sanitizers,leak_sanitizer=False)


if __name__=="__main__":
    with TemporaryDirectory() as directory:
        print(json.dumps(exercise(Path(directory)),sort_keys=True))
