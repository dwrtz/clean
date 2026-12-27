"""Run paired online collectors, stalled readers, allocator audits and M13 clients.
No hooks are compiled into the release object. A separate instrumented
translation unit is used only for the forced interleavings.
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

SOURCES = ("runtime/epoch_map.c","runtime/dispatch.c","epoch_map.h","batch.h",
           "cmap.h","dispatch.h","tests/epoch_stress.c","tests/epoch_stress.py",
           "tests/dispatch_stress.c")
BASE = ["-std=c17","-Wall","-Wextra","-Werror","-fno-lto","-pthread","-I.","-no-pie"]
WRAP = ["-DAUDIT",*["-Wl,--wrap="+sym for sym in (
    "malloc","calloc","aligned_alloc","free","pthread_mutex_init","pthread_mutex_destroy",
    "pthread_mutex_lock","pthread_mutex_unlock")]]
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
        for stem in ("epoch_map","dispatch"):
            run(frontend.CLANG,*mutex.CC,*flags,"-c","runtime/"+stem+".c","-o",stem+".o")
        run(frontend.CLANG,*mutex.CC,*flags,"-DCM_TEST_HOOKS","-c",
            "runtime/epoch_map.c","-o","hooked.o")

    def run_suite(extra):
        def check(source,provider,flags):
            run("gcc",*BASE,*extra,*flags,"tests/"+source+".c",provider,"dispatch.o","-o","stress")
            return json.loads(run("./stress"))
        normal = check("epoch_stress","epoch_map.o",[])
        require(normal["joined"]==90 and normal["sweep_passes"]==612 and
                normal["guarded_reads"]==normal["scalar_reads"]==184320 and
                normal["writes"]==147456 and normal["slots_filled"]==256 and
                normal["freed_under_overlapping_guards"]==2035,"short stress trace")
        audit = check("epoch_stress","epoch_map.o",WRAP)
        require(audit.keys()==normal.keys()|{"audit"} and
                all(audit[k]==v for k,v in normal.items()),"wrapper interference")
        hooks = check("epoch_stress","hooked.o",[*WRAP,"-DCM_TEST_HOOKS"])
        require(all(hooks[k]==v for k,v in normal.items()) and
                hooks["reads_while_writer_locked"]==4096 and hooks["forced_schedules"]==8,
                "incomplete interference schedule")
        client = check("dispatch_stress","epoch_map.o",[])
        require(client==json.loads((ROOT/"evidence/dispatch-stress.json").read_bytes())["trace"],
                "M13 dispatch behavior changed")
        return dict(ordinary=normal,audited=audit["audit"],hooked=hooks,dispatch=client)

    build([])
    artifacts = {n:digest(tmp/n) for n in ("epoch_map.o","dispatch.o")}
    for folder,name in [("dispatch","dispatch.o"),("epoch","epoch_map.o")]:
        file = ROOT/"evidence"/folder/name
        if folder=="dispatch" or file.exists():
            require(digest(file)==artifacts[name],"object mismatch for "+name)
    # Check the actual release instructions in addition to exercising the
    # wrappers. A syntactic guard on this target, not a machine-code proof.
    code = run("objdump","-d","--disassemble=cm_lookup","epoch_map.o").decode()
    require("<cm_lookup>:" in code and re.search(r"\bret[q]?\b",code) and
            not re.search(r"\b(callq?|lock|cmpxchg\w*|xchg\w*|xadd\w*|[mls]fence|syscall)\b",code),
            "unexpected read instruction")
    trace = run_suite(["-O2"])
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
