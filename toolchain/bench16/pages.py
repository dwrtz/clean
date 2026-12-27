"""Optional Linux page-fault diagnostic. Each observation uses a fresh process."""
from collections import Counter
import argparse
import json
from pathlib import Path
import random
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
import run

HERE=Path(__file__).resolve().parent
REPS=4
DIAG=HERE/"pages.json"
def build(d):
    meta=run.build(d)
    (d/"pages.c").write_bytes((HERE/"pages.c").read_bytes())
    code=[run.frontend.CLANG,*run.mutex.CC,"-c","pages.c","-o","pages.o"]
    sp.run(code,cwd=d,check=True,timeout=30)
    link=["pages.o" if s=="race.o" else "probe" if s=="runner" else s for s in run.LINK]
    sp.run(link,cwd=d,check=True,timeout=30)
    return dict(base=meta,flags=code[1:],link=link,script=run.digest(Path(__file__)),
                extra={s:run.digest(d/s) for s in ["pages.c","pages.o","probe"]})

def observe(d,width,name,touch,memory=0):
    text=sp.check_output(["./probe",str(width),str(run.BUILDS.index(name)),str(touch),str(memory)],
                         cwd=d,timeout=30,text=True)
    rows=[list(map(int,row.split())) for row in text.splitlines()]
    if memory: return rows
    result=[]
    for fl,*rest in rows:
        h=run.pack(rest)
        result.append([fl,sum(rest[2::2]),h])
    return result

def schedule(reps):
    rng=random.Random(172811)
    for i in range(reps):
        for width in rng.sample(run.WIDTHS,2):
            for name,touch in rng.sample([("m15",0),("m16",0),("m16",1)],3):
                yield [width,name,touch]

def expected(name):
    points=[]
    for n in range(run.PRE,run.END+1):
        if n&(n-1) and (n-1)&(n-2) and n!=run.END: continue
        base=16512+128
        cap=4*(1<<(n.bit_length()-1))-1
        table=lambda c: 24+16*c
        points.append([n,base+table(cap)+(table(2*cap+1) if name=='m16' and n>(cap+1)//4 else 0)])
    return points

def audit(oracle,raw,reps):
    for name in run.BUILDS:
        run.require(raw['memory'][name]==expected(name),"bytes after sweep")
    hist={}
    for row,case in zip(raw["trials"],schedule(reps),strict=True):
        width,name,touch=case
        setting=str(width)+name+str(touch)
        run.require(row[0]==case and len(row[1])==10,"phase count")
        out=hist.setdefault(setting,{})
        for i,p in enumerate(run.PHASES):
            counts=oracle[str(width)+name]['phase_counts']
            pairs=row[1][2*i:2*i+2]
            run.require(sum(t[1] for t in pairs)==counts[i],"put count")
            for idx,(faults,count,h) in enumerate(pairs):
                run.require((not idx and not faults) or (idx and faults>=count and bool(faults)==bool(count)),"faults")
                group=out.setdefault(p+str(idx),[0,Counter()])
                group[0]+=faults
                group[1].update(run.unpack(h,count))
    def stats(faults,h):
        return dict(puts=sum(h.values()),faults=faults,median=run.quantile(h,5000),p999=run.quantile(h,9990),
                    peak=max(h,default=0),slow=sum(v for k,v in h.items() if k>=10000))
    result={}
    for setting,groups in hist.items():
        total=Counter()
        faults=0
        for k,(f,h) in groups.items():
            faults+=f
            total.update(h)
        result[setting]={k:stats(f,h) for k,(f,h) in groups.items() if h}
        result[setting]["all"]=stats(faults,total)
    return result

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check",action="store_true")
    a=cli.parse_args()
    oracle=run.oracle()
    with TemporaryDirectory() as path:
        d=Path(path)
        inputs=build(d)
        reps=1 if a.check else REPS
        raw=dict(memory={name:observe(d,1,name,0,1) for name in run.BUILDS},
                 trials=[[case,observe(d,*case)] for case in schedule(reps)])
        summary=audit(oracle,raw,reps)
        if a.check:
            saved=json.loads(DIAG.read_bytes())
            run.require(saved["inputs"]==inputs and audit(oracle,saved["raw"],REPS)==saved["summary"],
                        "diagnostic mismatch")
            print(json.dumps(dict(status="pass",trials=REPS*6,checkpoints=sum(len(v) for v in raw["memory"].values()),
                                replayed=True,incremental_sha256=inputs["base"]["files"]["incremental_map.o"])))
        else:
            print(json.dumps(dict(inputs=inputs,host=run.host(),raw=raw,summary=summary),
                             sort_keys=True,separators=(",",":"),allow_nan=False))
