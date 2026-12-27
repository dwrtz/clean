"""Feed the same edge cases and arbitrary words to the compiled C kernel
and executable Lean specification. Also test semantic defects independently
of the release pins by extracting edited kernels and proving counterexamples.
"""
import collections
import json
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import clv, dispatch, mutex
from clv import require,sha
from core import dispatch_extract

MAX=2**64-1
OBJECTS=ROOT/"evidence/dispatch"
POLICY=b"import Std\n"+(ROOT/"core/DispatchPolicy.lean").read_bytes()+b"\n"
# cap, age, ready, oldest, now, drain
EDITS=[
    ("off_by_one","elapsed >= limit","elapsed > limit",(4,9,2,10,19,False)),
    ("oversize","p.cap > CM_BATCH_MAX","p.cap >= CM_BATCH_MAX",(64,0,65,1,1,False)),
    ("future","now < oldest","now > oldest",(4,1,1,42,41,False)),
    ("late_full","ready >= p.cap","ready > p.cap",(2,4,2,1,1,False)),
    ("drop_drain","ready, 0, CM_DRAIN","0, 0, CM_DRAIN",(5,100,3,0,0,True)),
    ("restart_timer","limit - elapsed","limit",(4,10,2,3,8,False)),
    ("overflow","p.age_ns < room","p.age_ns > room",(4,20,2,MAX-2,MAX,False)),
    ("wrap","now - oldest","oldest - now",(4,10,1,5,6,False)),
    ("wrong_reason","ready, 0, CM_AGE","ready, 0, CM_FULL",(4,0,1,0,0,False))
]


def cases():
    for cap in range(66):
        for ready in sorted({0,1,max(cap-1,0),cap,cap+1,65,MAX}):
            for oldest in (0,2**32+17,MAX-7,MAX):
                for age in (0,1,7,8,MAX):
                    deadline=min(MAX,oldest+age)
                    for now in sorted({oldest,deadline,MAX,max(oldest-1,0),max(deadline-1,0),min(MAX,deadline+1)}):
                        for drain in (0,1):
                            yield cap,age,ready,oldest,now,drain
    rng=random.Random(5713)
    for j in range(4096):
        yield (rng.randrange(1,65) if j%4 else rng.getrandbits(64),rng.getrandbits(64),
               rng.randrange(130),rng.getrandbits(64),rng.getrandbits(64),j%2)


def counterexamples(tmp):
    for f in ("cmap.h","batch.h","dispatch.h"):
        (tmp/f).write_bytes((ROOT/f).read_bytes())
    (tmp/"runtime").mkdir()
    original=(ROOT/"runtime/dispatch.c").read_text()
    definitions=[]
    proofs=[]
    for name,old,new,w in EDITS:
        require(original.count(old)==1,"stale mutation "+name)
        (tmp/"runtime/dispatch.c").write_text(original.replace(old,new))
        code=dispatch_extract.emit(tmp).decode().split("theorem extracted_exact")[0].replace(
            "def extracted ","def mutant_"+name+" ")
        definitions.append(code+"end Dispatch\n")
        cap,age,ready,oldest,now,drain=w
        flag=str(drain).lower()
        proofs.append(f"""theorem Dispatch.counter_{name} :
  Dispatch.mutant_{name} {cap} {age} {ready} {oldest} {now} {flag} ≠
    Dispatch.decidePoll ⟨{cap},{age}⟩ {ready} {oldest} {now} {flag} := by decide
#print axioms Dispatch.counter_{name}
""")
    code=POLICY+"\n".join(definitions+proofs).encode()
    names=["Dispatch.counter_"+m[0] for m in EDITS]
    return dict(sha256=sha(code),witnesses={m[0]:m[-1] for m in EDITS},
                audit=mutex.prove(tmp,code,names))


def exercise(tmp):
    data="".join(" ".join(map(str,row))+"\n" for row in cases()).encode()
    clv.run(["gcc","-O3","-std=c17","-pthread","-Wall","-Wextra","-Werror","-I",str(ROOT),
             str(ROOT/"tests/dispatch_compare.c"),
             *(str(OBJECTS/f) for f in ("dispatch.o","batch.o","unit.o","allocator.o")),
             "-o","compiled"],tmp)
    (tmp/"Compare.lean").write_bytes(POLICY+(ROOT/"tests/DispatchCompare.lean").read_bytes())
    def read(cmd):
        result=subprocess.run(cmd,input=data,stdout=subprocess.PIPE,cwd=tmp,timeout=120)
        require(result.returncode==0,"failed comparison "+str(result.stdout[:800]))
        return result.stdout
    compiled=read(["./compiled"])
    spec=read([clv.LEAN,*clv.LEAN_FLAGS,"--run","Compare.lean"])
    require(compiled==spec and compiled.count(b"\n")==data.count(b"\n"),"C and Lean disagree")
    groups=collections.Counter(int(x.split()[2]) for x in spec.splitlines())
    require(set(groups)==set(range(6)),"missing decision category")
    return dict(status="pass",count=sum(groups.values()),input=sha(data),output=sha(compiled),
                triggers=dict(zip(dispatch_extract.TAGS,[groups[i] for i in range(6)],strict=True)),
                differences=counterexamples(tmp))


if __name__=="__main__":
    with TemporaryDirectory() as temp:
        print(json.dumps(exercise(Path(temp)),sort_keys=True))
