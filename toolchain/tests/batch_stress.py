"""Verify native M12 batch calls, including overlap and injected denials.

A history is [width,calls]. Each call is [invoke,return,items]. The result
orders give a sequence of [call,shard] pairs, not observed lock timestamps.
Every call interval is bracketed by unique atomic event numbers. No call
must be atomic as a whole. Each nonempty group must be indivisible relative
to other accesses to its shard, respect batch order within that group and
follow all lower-numbered groups in the call.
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
FIELDS = "put key input ok output".split()
KEYS = (1,5,2)
MAX = 2**64-1


def require(ok, why):
    if not ok:
        raise ValueError(why)


def witness(width, calls, indivisible=False):
    """Search linear extensions and simulate outcomes on an independent dictionary.

    Ties belong to distinct operations within one call and are resolved
    by increasing shard index, preserving the original order inside a group.
    The optional stricter model tests whether the same record could even
    have arisen with atomic whole batches, for illustration only.
    """
    groups = []
    for idx,(_,_,items) in enumerate(calls):
        if indivisible:
            groups.append((idx,None,items))
        else:
            for shard in sorted({row[1]%width for row in items}):
                groups.append((idx,shard,[r for r in items if r[1]%width==shard]))
    prior = []
    for i,(a,_,_) in enumerate(groups):
        prior.append(sum(1 << j for j,(b,_,_) in enumerate(groups)
                         if (a==b and j<i) or calls[b][1]<calls[a][0]))
    full = (1<<len(groups))-1

    @lru_cache(maxsize=None)
    def visit(done,state):
        if done==full:
            return ()
        for i,(call,shard,items) in enumerate(groups):
            if done & (1<<i) or (prior[i] & ~done):
                continue
            data = dict(state)
            for put,key,val,ok,out in items:
                if put:
                    if out!=val or ok!=(key!=0):
                        break
                    if ok:
                        data[key]=val
                elif ok!=(key in data) or out!=data.get(key,val):
                    break
            else:
                tail=visit(done | (1<<i),tuple(sorted(data.items())))
                if tail is not None:
                    return ([call,shard],)+tail
        return None
    order=visit(0,())
    visit.cache_clear()
    return order


def controls():
    put=[1,1,42,1,42]
    miss=[0,1,81,0,81]
    hit=[0,1,81,1,42]
    controls={
        "lost_write":[[0,1,[put]],[2,3,[miss]]],
        "future_read":[[2,3,[put]],[0,1,[hit]]],
        "changed_default":[[0,1,[[0,1,81,0,0]]]],
        "wrong_echo":[[0,1,[[1,1,42,1,41]]]],
        "duplicate_misordered":[[0,1,[put,[1,1,55,1,55],hit]]],
        "same_group_split":[[0,3,[put,[0,1,81,1,55]]],[1,2,[[1,1,55,1,55]]]],
        # A client sees the update to shard 1, then a later client misses
        # the same batch's write to shard 0. That would require reverse order.
        "descending_shards":[[0,5,[[1,1,1,1,1],[1,2,2,1,2]]],
                             [1,2,[[0,1,7,1,1]]],[3,4,[[0,2,8,0,8]]]]
    }
    for label,calls in controls.items():
        require(witness(2,calls) is None,"accepted "+label)
    # One call writes both shards. The other sees the new first key and
    # old second key, which is legal only by interleaving shard groups.
    calls=[[0,3,[[1,2,22,1,22],[1,1,11,1,11]]],
           [1,2,[[0,2,9,1,22],[0,1,9,0,9]]]]
    require(witness(2,calls) is not None and witness(2,calls,True) is None,
            "positive interleaving control")
    return list(controls)


def request(seed,call,i):
    if call==6:
        return (0,KEYS[i],MAX)
    lane,j=divmod(call,2)
    a=(seed+call)%3
    position=(a+[0,1,0,2,1][i])%3
    put=i==1 or i==0 and (call+seed)%3!=0 or i==3 and (lane+seed+j)%2==0
    return (int(put),KEYS[position],1000+seed*100+call*5+i)


def validate(histories):
    require(len(histories)==128,"incomplete observations")
    orders=[]
    overlap=three=interleave=0
    for seed,(width,calls) in enumerate(histories):
        require(width==1<<(seed%4) and len(calls)==7,"wrong batch count or width")
        require(sorted(stamp for a,b,_ in calls for stamp in (a,b))==list(range(14)),
                "invalid event positions")
        for call,(start,stop,items) in enumerate(calls):
            require(start<stop and len(items)==(3 if call==6 else 5),"invalid call")
            if call==6:
                require(start==12 and stop==13,"premature final observation")
            elif call%2:
                require(start>calls[call-1][1],"per-thread order changed")
            for i,(put,key,val,ok,out) in enumerate(items):
                require((put,key,val)==request(seed,call,i),"changed operation")
                require(ok in (0,1) and 0<=out<=MAX,"invalid result")
        path=witness(width,calls)
        require(path is not None,"no group linearization in history "+str(seed))
        orders.append(list(path))
        interleave += witness(width,calls,True) is None
        peak=max(sum(a<=t<b for a,b,_ in calls) for t in range(14))
        overlap += peak>=2
        three += peak>=3
    return dict(schema=1,histories=histories,orders=orders,fields=FIELDS,
                overlap_batches=overlap,three_way_batches=three,
                requires_interleaving=interleave)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def exercise(tmp, record):
    def run(*args):
        return subprocess.run(args,cwd=tmp,env=ENV,stdout=subprocess.PIPE,
                              timeout=120,check=True).stdout

    sources = ("projects/table/unit.c","runtime/allocator.c","runtime/cmap.c",
               "runtime/batch.c","table.h","cmap.h","batch.h","tests/batch_stress.c")
    for name in sources:
        (tmp/Path(name).name).write_bytes((ROOT/name).read_bytes())

    def build(extra):
        run(frontend.CLANG,*frontend.FLAGS,*extra,"-c","unit.c","-o","unit.o")
        run(frontend.CLANG,frontend.FLAGS[0],"-std=c17","-O3","-fno-lto","-Wall",
            "-Wextra","-Werror",*extra,"-c","allocator.c","-o","allocator.o")
        run(frontend.CLANG,*LAUNCH,*extra,"-c","batch.c","-o","batch.o")

    build([])
    artifacts = {}
    for name in ("unit.o","allocator.o","batch.o"):
        path = tmp/name
        e = ROOT/"evidence"/("batch" if name=="batch.o" else "table")
        artifacts[name] = digest(path)
        if name=="batch.o" and not (e/name).is_file():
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
                "batch_stress.c","batch.o","unit.o","allocator.o","-o",label)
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
                  leak_sanitizer=False,histories_per_build=128,calls_per_history=7,items_per_history=33,
                  builds=6,impossible_histories_rejected=negative,
                  sources={file:digest(ROOT/file) for file in (*sources,"tests/batch_stress.py")})
    archived = ROOT/"evidence/batch-histories.json"
    if archived.exists():
        saved = json.loads(archived.read_bytes())
        cert = validate(saved["histories"])
        require(saved=={**cert,"artifacts":artifacts},"archived history witness mismatch")
        require(cert["three_way_batches"]>0,"archive lacks concurrent captures")
        report["archive"] = dict(sha256=digest(archived),overlap_batches=cert["overlap_batches"],
                                 three_way_batches=cert["three_way_batches"],requires_interleaving=cert["requires_interleaving"])
    return report


if __name__=="__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--record",type=Path,help="also save the raw production batch at a new path")
    args = p.parse_args()
    with TemporaryDirectory() as directory:
        print(json.dumps(exercise(Path(directory),args.record),sort_keys=True))
