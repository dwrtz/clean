"""Compare native allocation ledgers against an independent capacity model."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import run
from run import HERE, require

FIELDS="stage entries blocks bytes peak allocations frees collected".split()
WIDTHS=[1,16,256]
FLAGS=["-Wl,--wrap="+s for s in ("malloc","calloc","aligned_alloc","free")]


def model(width,modern):
    counts=[0]*width
    caps=[0]*width
    retired=[]
    rows=[]
    live={}
    peak=allocs=frees=0
    def acquire(tag,n):
        nonlocal peak,allocs
        require(tag not in live,"duplicate allocation")
        live[tag]=n
        peak=max(peak,sum(live.values()))
        allocs+=1
    def drop(tag):
        nonlocal frees
        del live[tag]
        frees+=1
    def mark(stage,i,removed=0):
        nonlocal peak
        size=sum(live.values())
        rows.append(dict(zip(FIELDS,[stage,i,len(live),size,peak,allocs,frees,removed],strict=True),
                         slots=sum(caps),active_shards=sum(c>0 for c in caps)))
        peak=size
    acquire("map",64+128*width)
    mark("empty",0)
    mask=(1<<64)-1
    for i in range(1,98305):
        h=((i^(i>>30))*0xbf58476d1ce4e5b9)&mask
        h=((h^(h>>27))*0x94d049bb133111eb)&mask
        shard=(h^(h>>31))%width
        old=caps[shard]
        if counts[shard]>=old//2:
            n=caps[shard]=2*old+1 if old else 15
            if modern:
                acquire((shard,n),16+16*n)
                if old:
                    retired.append((shard,old))
            else:
                for k in range(2):
                    acquire((shard,n,k),8*n)
                if old:
                    for k in range(2):
                        drop((shard,old,k))
        counts[shard]+=1
        if i in (7,8,1024):
            mark("insert",i)
        if i in (49152,98304):
            mark("grown",i)
            for tag in retired:
                drop(tag)
            mark("compact",i,len(retired))
            retired.clear()
            mark("reused",i)
    for tag in list(live):
        drop(tag)
    caps=[0]*width
    mark("destroy",0)
    return rows


def measure(tmp):
    meta=run.build(tmp)
    (tmp/"growth.c").write_bytes((HERE/"growth.c").read_bytes())
    link=["gcc","-pthread","-fno-lto","growth.o","m13.o","atomic_map.o","unit.o","allocator.o",
          *FLAGS,"-o","growth"]
    subprocess.run([run.frontend.CLANG,*run.mutex.CC,"-c","growth.c","-o","growth.o"],cwd=tmp,check=True)
    subprocess.run(link,cwd=tmp,check=True)
    native=subprocess.check_output(["./growth"],cwd=tmp,text=True,timeout=30).splitlines()
    observed=[]
    for row in native:
        stage,*vals=row.split()
        observed.append(dict(zip(FIELDS,[stage,*map(int,vals)],strict=True)))
    expected=[]
    for width in WIDTHS:
        for impl in ("M13","M14"):
            for row in model(width,impl=="M14"):
                expected.append(dict(shards=width,method=impl,**row))
    for row,obs in zip(expected,observed,strict=True):
        require({k:row[k] for k in FIELDS}==obs,f"growth mismatch {row!r} {obs!r}")
    return dict(results=expected,fields=FIELDS,flags=run.mutex.CC,link=link,build=meta,
                hashes={k:run.digest(tmp/k) for k in ("growth.c","growth.o","growth")})


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check",action="store_true")
    args=cli.parse_args()
    with TemporaryDirectory() as folder:
        result=measure(Path(folder))
    if args.check:
        require(result==json.loads((HERE/"growth.json").read_bytes()),"footprint changed")
        require(result["build"]==json.loads((HERE/"results.json").read_bytes())["config"]["build"],
                "different compiled objects")
        print(json.dumps(dict(status="pass",replayed=True,runs=6,checkpoints=len(result["results"]),
                              unique_inserts=98304*6,atomic_sha256=result["build"]["files"]["atomic_map.o"]),sort_keys=True))
    else:
        print(json.dumps(result,indent=2,sort_keys=True))
