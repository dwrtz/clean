"""Single-core diagnostic. Measure execution time separately from elapsed time."""
from pathlib import Path
from tempfile import TemporaryDirectory
from statistics import median
import argparse
import json
import os
import random
import subprocess as sp
import run

TRACES=[(16,run.END),(1,run.FULL)]
SEEDS=[181511,181512]

def order(seed,probe=False):
    rnd=random.Random(seed)
    for w,n in TRACES:
        perms=rnd.sample(range(6),6)
        pick=rnd.sample(range(6),6)
        for r in [-1] if probe else [-1,*perms]:
            for j in (0,1,5,2,4,3):
                yield [w,n,pick[(r+j)%6]]

def summary(rows,seed,checks,probe=False):
    grouped={}
    for want,row in zip(order(seed,probe),rows,strict=True):
        w,n,p,write,read,wall_w,wall_r,h=row
        run.require(row[:3]==want and min(write,read,wall_w,wall_r)>0 and h==checks[str(n)],"CPU record")
        grouped.setdefault((w,p),[]).append([write/(n-run.PRE),read/1048576,wall_w/write,wall_r/read])
    if probe:return
    out=[]
    for w,n in TRACES:
        for p,provider in enumerate(run.BUILDS):
            obs=grouped[w,p][1:]
            item=dict(width=w,limit=n,provider=provider)
            for i,k in enumerate(("write_ns","read_ns","write_wall_multiple","read_wall_multiple")):
                item[k]=median(x[i] for x in obs)
                if i>=2:continue
                for j,other in enumerate(run.BUILDS):
                    base=grouped[w,j][1:]
                    ratio=[x[i]/y[i] for x,y in zip(obs,base,strict=True)]
                    item[k+"_vs_"+other]=median(ratio)
                    item[k+"_wins_vs_"+other]=sum(x<1 for x in ratio)
            out.append(item)
    return out

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check",action="store_true")
    a=cli.parse_args()
    cpus=sorted(os.sched_getaffinity(0))
    cpu=cpus[-2] if len(cpus)>1 else cpus[0]
    os.sched_setaffinity(0,{cpu})
    with TemporaryDirectory() as folder:
        d=Path(folder)
        meta=run.build(d)
        (d/"cpu.c").write_bytes((run.HERE/"cpu.c").read_bytes())
        sp.run([run.frontend.CLANG,*run.mutex.CC,"-c","cpu.c","-o","cpu.o"],check=True,cwd=d)
        sp.run([*run.LINK,"cpu.o","-o","probe"],check=True,cwd=d)
        config=dict(build=meta,c=digest(d/"cpu.c"),py=digest(Path(__file__)),probe=digest(d/"probe"))
        def test(seed):
            inp="".join("%d %d %d\n"%tuple(x) for x in order(seed,a.check))
            raw=sp.check_output(["./probe"],input=inp.encode(),cwd=d,timeout=120)
            return [list(map(int,x.split())) for x in raw.splitlines()]
        if a.check:
            saved=json.loads((run.HERE/"cpu.json").read_bytes())
            run.require(saved["config"]==config and len(saved["runs"])==2,"CPU build")
            ref=json.loads((run.HERE/"run1.json").read_bytes())["config"]["oracle"]
            checks={str(n):ref["checksum"+str(n)] for w,n in TRACES}
            summary(test(SEEDS[0]),SEEDS[0],checks,True)
            for seed,r in zip(SEEDS,saved["runs"],strict=True):
                run.require(r["seed"]==seed and r["summary"]==summary(r["raw"],seed,checks),"CPU trial")
            print("Reconstructed 144 single-thread CPU trials and ran 12 fresh checks")
        else:
            records=[]
            for seed in SEEDS:
                raw=test(seed)
                checks={str(r[1]):r[-1] for r in raw}
                records.append(dict(raw=raw,seed=seed,summary=summary(raw,seed,checks)))
            print(json.dumps(dict(cpu=cpu,config=config,runs=records),sort_keys=True))

digest=run.digest
if __name__=="__main__":
    main()
