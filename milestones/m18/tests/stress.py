"""Exercise real concurrent histories and replay all observation constraints.

A raw row holds invocation, response, is_write, key, input, success and output.
Writes pass their values as input. Reads start with a private sentinel. Event
numbers come from one atomic counter and are unique per batch. Only the inputs
and validation counts are deterministic. The optional production archive
retains all outcomes from one run, including its schedule and witness order.
"""
import argparse
from functools import lru_cache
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

COMMON = ["-std=c17", "-fno-lto", "-Wall", "-Wextra", "-Werror"]
LAUNCH = [frontend.FLAGS[0], "-std=c17", "-O3", "-fno-lto", "-pthread",
          "-Wall", "-Wextra", "-Werror", "-I."]
WRAP = ["-Wl,--wrap="+fn for fn in ("pthread_mutex_init","pthread_mutex_destroy",
        "pthread_mutex_lock","pthread_mutex_unlock","aligned_alloc","free","calloc",
        "table_put","table_get")]
SAN = ["-O1", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
ENV = {k:v for k,v in os.environ.items() if k not in {
    "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "CCC_OVERRIDE_OPTIONS",
    "COMPILER_PATH", "GCC_EXEC_PREFIX"}}
# This traced host cannot run LeakSanitizer reliably. The instrumentation
# validates block identities and mutex destruction, including failed opens.
ENV.update(ASAN_OPTIONS="detect_leaks=0", TSAN_OPTIONS="halt_on_error=1",
           UBSAN_OPTIONS="halt_on_error=1")
FIELDS = "invoke return write key input ok output".split()
KEYS = (1,5,2)
MAX = 2**64-1


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def witness(rows):
    """Exhaust linear extensions until one matches every observed result.

    The checked histories use positive keys, no injected failures and small
    initialized maps. The setup keys are disjoint from all observed keys.
    """
    prior = [sum(1<<j for j,r in enumerate(rows) if r[1] < op[0]) for op in rows]
    all_done = (1<<len(rows))-1

    @lru_cache(maxsize=None)
    def search(done, state):
        if done == all_done:
            return ()
        model = dict(state)
        for i,(_,_,put,key,arg,ok,out) in enumerate(rows):
            if done & (1<<i) or prior[i] & ~done:
                continue
            if put:
                if not ok or out != arg:
                    continue
                after = tuple(sorted({**model,key:arg}.items()))
            else:
                if ok != (key in model) or out != model.get(key,arg):
                    continue
                after = state
            path = search(done|(1<<i), after)
            if path is not None:
                return (i,)+path
        return None

    order = search(0,())
    search.cache_clear()
    return order


def controls():
    # The first listed write overlaps both other calls, but cannot be
    # placed first. This requires a search that can backtrack.
    ambiguous = [(0,5,1,1,7,1,7), (1,2,1,1,9,1,9), (3,4,0,1,0,1,7)]
    require(witness(ambiguous)==(1,0,2), "valid overlapping history rejected")
    bad = {
        "stale": [(0,1,1,1,8,1,8), (2,3,1,1,9,1,9), (4,5,0,1,0,1,8)],
        "future": [(0,1,0,1,0,1,9), (2,3,1,1,9,1,9)],
        "modified_miss": [(0,1,0,1,9,0,7)],
        "disappearing_write": [(0,5,1,1,7,1,7),(1,2,0,1,9,1,7),(3,4,0,1,9,0,9)],
        "wrong_key": [(0,3,1,5,8,1,8),(1,2,0,1,9,1,8)],
    }
    for name,rows in bad.items():
        require(witness(rows) is None, "accepted impossible history: "+name)
    return list(bad)


def validate(batches):
    require(len(batches)==128, "wrong batch count")
    orders = []
    overlaps = three = 0
    for seed,(width,rows) in enumerate(batches):
        require(width==1<<(seed%4) and len(rows)==12,"batch shape")
        require(sorted(t for row in rows for t in row[:2])==list(range(24)), "invalid clock")
        for idx,row in enumerate(rows):
            a,b,put,key,arg,ok,out = row
            require(all(type(x) is int and 0<=x<=MAX for x in row) and a<b and ok in (0,1),
                    "invalid event")
            lane,j = divmod(idx,3)
            if lane<3:
                pos = (seed>>(j+2))%3
                if j:
                    pos = (pos+lane+(seed%2)*j)%3
                exp = (int((lane+j+seed)%3!=1),KEYS[pos],100+seed*10+idx)
            else:
                exp = (0,KEYS[j],MAX)
                require(a>=18, "premature final observation")
            if j:
                require(a>rows[idx-1][1], "per-thread order changed")
            require((put,key,arg)==exp, "event request differs from workload")
        path = witness(rows)
        require(path is not None, "no legal linearization in batch "+str(seed)+" "+str(rows))
        orders.append(list(path))
        active = peak = 0
        for stamp in sorted([r[0] for r in rows]):
            active = sum(r[0] <= stamp < r[1] for r in rows)
            peak = max(peak,active)
        overlaps += peak>=2
        three += peak>=3
    return dict(histories=batches, fields=FIELDS, orders=orders, overlap_batches=overlaps,
                three_way_batches=three, schema=1)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def exercise(tmp, record):
    def run(*args):
        return subprocess.run(args,cwd=tmp,env=ENV,stdout=subprocess.PIPE,
                              timeout=120,check=True).stdout

    sources = ("projects/table/unit.c","runtime/allocator.c","runtime/cmap.c",
               "table.h","cmap.h","tests/stress.c")
    for name in sources:
        (tmp/Path(name).name).write_bytes((ROOT/name).read_bytes())

    def build(extra):
        run(frontend.CLANG,*frontend.FLAGS,*extra,"-c","unit.c","-o","unit.o")
        run(frontend.CLANG,frontend.FLAGS[0],"-std=c17","-O3","-fno-lto","-Wall",
            "-Wextra","-Werror",*extra,"-c","allocator.c","-o","allocator.o")
        run(frontend.CLANG,*LAUNCH,*extra,"-c","cmap.c","-o","cmap.o")

    build([])
    artifacts = {}
    for name in ("unit.o","allocator.o","cmap.o"):
        path = tmp/name
        e = ROOT/"evidence"/("map" if name=="cmap.o" else "table")
        artifacts[name] = digest(path)
        if name=="cmap.o" and not (e/name).is_file():
            continue
        require((e/name).read_bytes()==path.read_bytes(),name+" differs from archived object")
        path.write_bytes((e/name).read_bytes())
        if (e/"receipt.json").is_file():
            receipt = json.loads((e/"receipt.json").read_bytes())
            require(receipt["artifacts"][name]==artifacts[name],"receipt mismatch: "+name)

    def traces(extra,production=False):
        result = {}
        for label,opts in [("production",[]),("audit",["-DAUDIT",*WRAP])]:
            run("gcc",*COMMON,"-pthread","-no-pie",*extra,*opts,
                "stress.c","cmap.o","unit.o","allocator.o","-o",label)
            trace = json.loads(run("./"+label))
            cert = validate(trace.pop("histories"))
            result[label] = trace
            if production and record and label=="production":
                with record.open("x") as f:
                    json.dump({**cert,"artifacts":artifacts},f,separators=(",",":"))
                    f.write("\n")
        require(result["production"]["ordinary"]==result["audit"]["ordinary"],
                "wrapped call counts differ")
        return result["audit"]

    negative = controls()
    base = traces(["-O2"],production=True)
    matched = []
    for name in ("address,undefined","thread"):
        extra = [*SAN,"-fsanitize="+name]
        build(extra)
        require(traces(extra)==base,name+" resource counts differ")
        matched.append(name)
    report = dict(status="pass",trace=base,sanitizers_matched=matched,artifacts=artifacts,
                  leak_sanitizer=False,histories_per_build=128,operations_per_history=12,
                  builds=6,impossible_histories_rejected=negative,
                  sources={file:digest(ROOT/file) for file in (*sources,"tests/stress.py")})
    archived = ROOT/"evidence/histories.json"
    if archived.exists():
        saved = json.loads(archived.read_bytes())
        cert = validate(saved["histories"])
        require(saved=={**cert,"artifacts":artifacts},"archived history witness mismatch")
        require(cert["three_way_batches"]>0,"archive lacks concurrent captures")
        report["archive"] = dict(sha256=digest(archived),overlap_batches=cert["overlap_batches"],
                                 three_way_batches=cert["three_way_batches"])
    return report


if __name__=="__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--record",type=Path,help="also save the raw production batch at a new path")
    args = p.parse_args()
    with TemporaryDirectory() as directory:
        print(json.dumps(exercise(Path(directory),args.record),sort_keys=True))
