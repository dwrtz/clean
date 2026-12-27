"""Exercise the production M18 object and separate builds with test-only hooks.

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

SOURCES = ("runtime/delayed_map.c","runtime/dispatch.c","delayed_map.h",
           "epoch_map.h","batch.h","cmap.h","dispatch.h","tests/delayed_stress.c",
           "tests/delayed_stress.py","tests/dispatch_stress.c","tests/epoch_stress.c")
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


PROFILES = [
    ("delayed_map.o",64,16,178,254,268),
    ("fast.o",64,32,116,116,128),
    ("smooth.o",32,16,240,254,268)
]


def timeline(init,visit):
    """Independent reconstruction of one no-collision run, after each call."""
    out=[]
    used=768
    a,b=1024-4096//init-2048//visit,1024-2048//visit
    z=scan=0
    for j in range(259):
        write=j not in (0,258)
        new=write and j!=233
        key=int(write)*(used+int(new))
        prev_z,prev_scan=z,scan
        used+=new
        z=min(4095,max(0,used-a)*init)
        scan=min(2047,max(0,used-b)*visit)
        copied=sum(1<=i<=min(1023,used) for i in range(prev_scan,scan))
        visible=7000 if j>=233 else 1000 if j>=232 else 0
        out.append([used,key,4095*int(z>0 and not prev_z),z-prev_z,scan-prev_scan,copied,
                    int(write and key!=1024 and key<prev_scan),z,scan,int(key==1024),visible,
                    int(j!=258)*(24+16*2047)+int(z>0)*(24+16*4095)])
    return out


def exercise(tmp):
    def run(*args):
        return subprocess.run(args,cwd=tmp,env=ENV,check=True,timeout=90,
                              stdout=subprocess.PIPE).stdout

    for n in SOURCES:
        (tmp/n).parent.mkdir(parents=True,exist_ok=True)
        (tmp/n).write_bytes((ROOT/n).read_bytes())

    def build(flags):
        run(frontend.CLANG,*mutex.CC,*flags,"-c","runtime/dispatch.c","-o","dispatch.o")
        for p,(name,*_) in enumerate(PROFILES):
            for suffix,hook in [("",[]),("hook-",["-DCM_TEST_HOOKS"])]:
                run(frontend.CLANG,*mutex.CC,*profile(p),*hook,*flags,"-c",
                    "runtime/delayed_map.c","-o",suffix+name)

    def profile(p):
        return [f"-DCM_PROFILE={p}"] if p else []

    legacy=json.loads((ROOT/"evidence/epoch-stress.json").read_bytes())["trace"]["ordinary"]
    dispatcher=json.loads((ROOT/"evidence/dispatch-stress.json").read_bytes())["trace"]

    def suite(p,extra):
        name,init,visit,partial,inserts,updates=PROFILES[p]
        def check(source,provider=name,flags=()):
            run("gcc",*BASE,*extra,*profile(p),*flags,"tests/"+source+".c",provider,
                "dispatch.o","-o","stress")
            return json.loads(run("./stress"))
        normal=check("epoch_stress")
        require(normal==legacy,"M15 concurrency trace changed")
        client=check("dispatch_stress")
        require(client==dispatcher,"M13 dispatch behavior changed")
        audit=check("delayed_stress",flags=WRAP)
        hooks=check("delayed_stress","hook-"+name,[*WRAP,"-DCM_TEST_HOOKS"])
        require(all(hooks[k]==v for k,v in audit.items() if k!="audit"),"instrumented results changed")
        require(hooks["pauses"]==14 and hooks["reads_while_locked"]==12288 and
                hooks["delayed_resizes"]==9 and audit["partial_teardowns"]==partial and
                audit["teardowns"]==514 and audit["collision_keys"]==2048 and
                audit["allocation_denials"]==27 and audit["init_denials"]==9 and
                hooks["measured_work"]["mirrored_inserts"]==inserts and
                hooks["measured_work"]["mirrored_overwrites"]==updates,"incomplete migration tests")
        require(hooks["timeline"]==timeline(init,visit),"profile disagrees with independent migration trace")
        for counts in (audit["audit"],hooks["audit"]):
            require(counts["bytes_outstanding"]==0 and
                    counts["map_blocks"]+counts["generation_blocks"]==counts["released"] and
                    counts["mutex_inits"]==counts["mutex_destroys"] and
                    counts["locks"]==counts["unlocks"],"unbalanced lifetime")
        return dict(ordinary=normal,audited=audit,hooked=hooks,dispatch=client)

    build([])
    artifacts={n:digest(tmp/n) for n in ["dispatch.o",*(row[0] for row in PROFILES)]}
    for name,h in artifacts.items():
        folder="dispatch" if name=="dispatch.o" else "delayed"
        file=ROOT/"evidence"/folder/name
        if folder=="dispatch" or file.exists():
            require(digest(file)==h,"object mismatch for "+name)
        if name=="dispatch.o":
            continue
        code=run("objdump","-d","--disassemble=cm_lookup",name).decode()
        require("<cm_lookup>:" in code and re.search(r"\bret[q]?\b",code) and
                not re.search(r"\b(callq?|lock|cmpxchg\w*|xchg\w*|xadd\w*|[mls]fence|syscall)\b",code),
                "unexpected read instruction in "+name)
    def run_suite(extra):
        return {row[0]:suite(p,extra) for p,row in enumerate(PROFILES)}
    trace=run_suite(["-O2"])
    data=re.findall(r'^const TRACE=(.*);$',(ROOT/"Delayed.html").read_text(),re.MULTILINE)
    require(len(data)==1 and json.loads(data[0])==[trace[row[0]]["hooked"]["timeline"] for row in PROFILES],
            "migration viewer disagrees with instrumented C")
    sanitizers=["address,undefined","thread"]
    for mode in sanitizers:
        extra=["-O1","-fno-omit-frame-pointer","-fno-sanitize-recover=all","-fsanitize="+mode]
        build(extra)
        require(trace==run_suite(extra),mode+" changed the results")
    return dict(status="pass",trace=trace,artifacts=artifacts,
                sources={name:digest(tmp/name) for name in SOURCES},
                manual_lookup_disassembly_checked=True,executables=36,
                sanitizers_matched=sanitizers,leak_sanitizer=False)


if __name__=="__main__":
    with TemporaryDirectory() as directory:
        print(json.dumps(exercise(Path(directory)),sort_keys=True))
