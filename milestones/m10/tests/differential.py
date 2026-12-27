"""Compare a direct scalar oracle, validated IR, Lean and two pthread builds.

Each row records the metadata allocation, successful launches, per-slice
offsets, lengths and reductions, full output, and final reduction. Injected
creation denials use one-based ordinals. Zero means successful creation.
"""
from hashlib import sha256
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import json
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from core import emit, frontend, ir

MASK = (1 << 64) - 1
SEED = 109127
EDGES = [0,1,2,7,255,256,2**32-1,2**32,2**63,MASK-1,MASK]
ENV = {k:v for k,v in os.environ.items() if k not in {
    "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "CCC_OVERRIDE_OPTIONS",
    "COMPILER_PATH", "GCC_EXEC_PREFIX", "LEAN_PATH", "LEAN_SRC_PATH"}}

LEAN_DRIVER = r"""
namespace Differential
open Project.F_clip_chunk

def execute (input : Array Nat) : Option String := do
  let n := input[0]!
  let asked := input[1]!
  let param := input[2]!
  let alloc := input[3]! == 1
  let deny := input[4]!
  let w := FJ.width n asked
  let mem := FJ.hasJobs n asked alloc
  let count := FJ.plan n asked alloc (fun j => j + 1 != deny)
  let mut values : Array Nat := #[]
  let mut spans : Array (List Nat) := #[]
  let mut output : Array Nat := #[]
  if n > 0 then
    for j in [:count+1] do
      let a := FJ.start n w j
      let b := FJ.stop n w count j
      guard (a < b && b <= n)
      let read := fun (i : Nat) => input[5+a+i]!
      let src : CL.Buf := ⟨b-a, read⟩
      let dst : CL.Buf := ⟨b-a,fun i => input[5+n+a+i]!⟩
      let some (t, some r) := body (b-a+1) (init ⟨src,dst,b-a,param⟩) | none
      guard (t.a.p_src.size == b-a && t.a.p_dst.size == b-a)
      spans := spans.push [a,b-a,r]
      values := values.push r
      for i in [:b-a] do
        guard (t.a.p_src.data i == read i)
        output := output.push (t.a.p_dst.data i)
  let total := if n == 0 then 0 else FJ.fold (fun i => values[i]!) count count
  let memBit : Nat := if mem then 1 else 0
  return "[" ++ toString memBit ++ "," ++ toString count ++ "," ++
    toString total ++ "," ++ toString spans.toList ++ "," ++ toString output.toList ++ "]"
end Differential

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let input := ((line.trim.splitOn " ").map (fun s => s.toNat?.get!)).toArray
    IO.println ((Differential.execute input).getD "null")
"""

# Only the main thread mutates the launcher counters. Per-lane observation
# slots are indexed by offset and inspected after all joins, regardless of
# scheduler order. Each successful call still runs the submitted worker.
C_DRIVER = r"""
#include "parallel_clip.h"
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define REQUIRE(ok) do { if (!(ok)) { fprintf(stderr,"native differential error at %d\n",__LINE__); abort(); } } while (0)
enum { MAX_N = 512 };
static size_t src[MAX_N], dst[MAX_N], save[MAX_N];
static size_t n, asked, ceiling, alloc, deny, attempts, launched, joined, mem, freed;
static size_t lengths[MAX_N], answers[MAX_N];
static atomic_bool called[MAX_N];
static int active;

extern void *__real_malloc(size_t);
extern void __real_free(void *);
extern int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
extern int __real_pthread_join(pthread_t, void **);
extern size_t __real_clip_chunk(const size_t *, size_t *, size_t, size_t);

void *__wrap_malloc(size_t bytes)
{
    if (!active) return __real_malloc(bytes);
    if (!alloc) return NULL;
    REQUIRE(!mem && bytes);
    void *p = __real_malloc(bytes);
    REQUIRE(p);
    mem = 1;
    return p;
}

void __wrap_free(void *p)
{
    if (active) {
        REQUIRE(p && mem && !freed && launched == joined);
        freed = 1;
    }
    __real_free(p);
}

int __wrap_pthread_create(pthread_t *tid, const pthread_attr_t *attrs,
                          void *(*entry)(void *), void *arg)
{
    REQUIRE(active && mem && !joined && launched == attempts);
    if (++attempts == deny) return EAGAIN;
    REQUIRE(!__real_pthread_create(tid,attrs,entry,arg));
    ++launched;
    return 0;
}

int __wrap_pthread_join(pthread_t id, void **r)
{
    REQUIRE(active && joined < launched && !__real_pthread_join(id,r));
    ++joined;
    return 0;
}

size_t __wrap_clip_chunk(const size_t *in, size_t *out, size_t len, size_t param)
{
    size_t index = (size_t)(in-src);
    REQUIRE(index < n && out == dst + index && len && len <= n-index && param == ceiling);
    REQUIRE(!atomic_exchange_explicit(&called[index],1,memory_order_relaxed));
    lengths[index] = len;
    answers[index] = __real_clip_chunk(in,out,len,param);
    return answers[index];
}

int main(void)
{
    REQUIRE(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    while (scanf("%zu %zu %zu %zu %zu", &n,&asked,&ceiling,&alloc,&deny) == 5) {
        REQUIRE(n <= MAX_N);
        for (size_t i=0; i<n; ++i) {
            REQUIRE(scanf("%zu", &src[i])==1);
            save[i] = src[i];
            atomic_init(&called[i],0);
        }
        for (size_t i=0; i<n; ++i) REQUIRE(scanf("%zu", &dst[i])==1);
        attempts = launched = joined = mem = freed = 0;
        active = 1;
        size_t result = parallel_clip(n ? src : NULL,n ? dst : NULL,n,ceiling,asked);
        active = 0;
        REQUIRE(joined == launched && freed == mem && (!deny || attempts == deny));
        REQUIRE(!memcmp(save,src,n*sizeof(size_t)));
        printf("[%zu,%zu,%zu,[",mem,launched,result);
        const char *comma = "";
        for (size_t i=0; i<n; ++i) {
            if (atomic_load_explicit(&called[i],memory_order_relaxed)) {
                printf("%s[%zu,%zu,%zu]",comma,i,lengths[i],answers[i]);
                comma = ",";
            }
        }
        printf("],[");
        for (size_t i=0; i<n; ++i) printf("%s%zu",i ? "," : "",dst[i]);
        puts("]]");
    }
    REQUIRE(feof(stdin));
}
"""


def schedules(n, asked):
    w = min(n,asked or 1)
    yield 1,0
    if w > 1:
        yield 0,0
        for deny in range(1,w):
            yield 1,deny


def cases():
    rng = Random(SEED)
    for n in range(11):
        for asked in [*range(n+3), MASK]:
            for cap in (0,MASK,EDGES[n],rng.getrandbits(64)):
                src = [rng.choice([cap, *EDGES, rng.getrandbits(64)]) for _ in range(n)]
                dst = [MASK - min(z,cap) for z in src]
                for alloc,deny in schedules(n,asked):
                    yield [n,asked,cap,alloc,deny,src,dst]
    for n in (11,15,16,17):
        src = [MASK-i for i in range(n)]
        for alloc,deny in schedules(n,MASK):
            yield [n,MASK,MASK-n//2,alloc,deny,src,[0]*n]
    for _ in range(128):
        n, asked, cap = rng.randint(18,257), rng.randrange(18), rng.getrandbits(64)
        alloc,deny = rng.choice(list(schedules(n,asked)))
        src = [cap if i%11==0 else rng.getrandbits(64) for i in range(n)]
        dst = [rng.getrandbits(64) for _ in range(n)]
        yield [n,asked,cap,alloc,deny,src,dst]


def oracle(case):
    n,asked,cap,alloc,deny,src,_ = case
    w = min(n,asked or 1)
    jobs = int(w>1 and alloc)
    s = (deny or w)-1 if jobs else 0
    spans, cursor = [], 0
    if n:
        q,r = divmod(n,w)
        for lane in range(s+1):
            length = n-cursor if lane==s else q+int(lane<r)
            hits = sum(z > cap for z in src[cursor:cursor+length])
            spans.append([cursor,length,hits])
            cursor += length
    return [jobs,s,sum(z > cap for z in src),spans,[min(z,cap) for z in src]]


def interpret(unit,case):
    n,asked,cap,alloc,deny,src,dst = case
    width = min(n,max(1,asked))
    jobs = bool(1 < width and width-1 <= MASK//48 and alloc)
    started = 0
    if jobs:
        while started+1 < width and started+1 != deny:
            started += 1
    spans, out = [], dst.copy()
    if not n:
        return [0,0,0,[],[]]
    q,r = divmod(n,width)
    for j in range(started+1):
        lo = j*q+min(j,r)
        hi = (j+1)*q+min(j+1,r) if j<started else n
        inputs = dict(src=src[lo:hi],dst=dst[lo:hi],n=hi-lo,ceiling=cap)
        t,v = ir.run(unit,"clip_chunk",inputs,hi-lo+1)
        if t['src'] != inputs['src']:
            raise ValueError("IR changed input")
        spans.append([lo,hi-lo,v])
        out[lo:hi] = t["dst"]
    result = spans[-1][2]
    for _,_,value in spans[:-1]:
        result += value
    return [int(jobs),started,result,spans,out]


def digest(data):
    return sha256(data).hexdigest()


def check(tmp):
    def run(cmd,stdin=b""):
        p = subprocess.run(cmd,cwd=tmp,env=ENV,input=stdin,capture_output=True,timeout=120)
        if p.returncode or p.stderr:
            raise ValueError(f"{cmd[0]} failed ({p.returncode}) "+(p.stderr+p.stdout).decode(errors="replace")[:1800])
        return p.stdout

    inputs = list(cases())
    wire = "".join(" ".join(map(str,[n,w,t,alloc,deny,*src,*dst]))+"\n"
                   for n,w,t,alloc,deny,src,dst in inputs).encode()
    expected = [oracle(c) for c in inputs]
    hashes = {}

    def compare(name,rows):
        if len(rows)!=len(expected):
            raise ValueError(f"{name} returned {len(rows)} rows, expected {len(expected)}")
        h = sha256()
        for i,(row,ref) in enumerate(zip(rows,expected)):
            data = json.dumps(row,separators=(",",":")).encode()
            if data != json.dumps(ref,separators=(",",":")).encode():
                raise ValueError(f"{name} mismatch at {i} for {inputs[i][:5]}: {row!r} != {ref!r}")
            h.update(data+b"\n")
        hashes[name] = h.hexdigest()

    compare("oracle",expected)
    source = (ROOT/"projects/clip/unit.c").read_bytes()
    unit = frontend.extract(source)
    ir.validate(unit)
    compare("ir",[interpret(unit,case) for case in inputs])
    lean = emit.generate(unit,(ROOT/"projects/clip/Spec.lean").read_text(),"",audit=False)
    for name in ("Partition","Lifecycle"):
        lean += "\n" + (ROOT/f"core/{name}.lean").read_text().removeprefix("import Std")
    lean += LEAN_DRIVER
    (tmp/"Diff.lean").write_text(lean)
    lines = run([os.environ.get("LEAN","lean"),"-t0","-DmaxHeartbeats=4800000",
                 "-DmaxRecDepth=4096","-DwarningAsError=true","-Dlinter.unusedSimpArgs=false",
                 "--run","Diff.lean"],wire).splitlines()
    compare("lean",[json.loads(line) for line in lines])

    launcher = ((ROOT/"runtime/fork.c.in").read_bytes().replace(b"@ENTRY@",b"parallel_clip")
                .replace(b"@WORKER@",b"clip_chunk"))
    (tmp/"driver.c").write_text(C_DRIVER)
    (tmp/"parallel_clip.h").write_bytes((ROOT/"parallel_clip.h").read_bytes())
    (tmp/"unit.c").write_bytes(source)
    (tmp/"launcher.c").write_bytes(launcher)
    evidence = ROOT/"evidence/clip"
    artifacts = {}
    if evidence.exists():
        receipt = json.loads((evidence/"receipt.json").read_bytes())
        if receipt["inputs"]["unit.c"] != digest(source):
            raise ValueError("source differs from receipt")
    wraps = ["-Wl,--wrap="+s for s in ("pthread_create","pthread_join","malloc","free","clip_chunk")]
    for level in ("O0","O3"):
        run([frontend.CLANG,*frontend.FLAGS,"-"+level,"-c","unit.c","-o","unit.o"])
        run([frontend.CLANG,frontend.FLAGS[0],"-std=c17","-"+level,"-fno-lto","-pthread",
             "-Wall","-Wextra","-Werror","-c","launcher.c","-o","launcher.o"])
        artifacts[level] = {}
        for name in ("unit.o","launcher.o","launcher.c"):
            data = (tmp/name).read_bytes()
            artifacts[level][name] = digest(data)
            if level=="O3" and evidence.exists():
                if (evidence/name).read_bytes()!=data or receipt["artifacts"][name]!=digest(data):
                    raise ValueError("receipt mismatch "+name)
                (tmp/name).write_bytes((evidence/name).read_bytes())
        run(["gcc","-std=c17","-O2","-fno-lto","-pthread","-Wall","-Wextra","-Werror",
             *wraps,"driver.c","unit.o","launcher.o","-o","execute"])
        compare(level,[json.loads(line) for line in run(["./execute"],wire).splitlines()])
    return dict(status="pass",cases=len(inputs),words=sum(c[0] for c in inputs),
                allocation_denials=sum(not c[3] for c in inputs),
                creation_denials=sum(c[4]>0 for c in inputs),partial_starts=sum(c[4]>1 for c in inputs),
                empty=sum(not c[0] for c in inputs),slices=sum(len(r[3]) for r in expected),
                launched_per_native_build=sum(r[1] for r in expected),results=hashes,
                artifacts=artifacts,checked_receipt=evidence.exists(),seed=SEED,
                sha256=dict(cases=digest(wire),lean=digest(lean.encode()),unit=digest(source),
                            driver=digest(C_DRIVER.encode()),harness=digest(Path(__file__).read_bytes())))


if __name__ == "__main__":
    with TemporaryDirectory() as path:
        print(json.dumps(check(Path(path)),sort_keys=True))
