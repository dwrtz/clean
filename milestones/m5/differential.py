#!/usr/bin/env python3
"""Execute identical operations against the checked Lean interpreter and native C."""
import json
import os
from pathlib import Path
import random
import shutil
import subprocess as sp
import tempfile

import generator
import validator as v
from audit import check_lock

SEED=727787
ROOT=v.ROOT


def trace():
    # 0 reserve, 1 write, 2 read, 3 self append, 4 destroy.
    # Two operands and an allocation grant bit are supplied on every line.
    ops=[(1,0,0,0),(2,0,0,1),(0,2**64-1,0,1),(1,8,2**32-4,1),
         (2,6,0,0),(1,2,9,1),(3,1,3,0),(3,0,4,0),(3,0,4,1),
         (3,10,2,1),(2,11,0,1),(4,0,0,0)]
    rng=random.Random(SEED)
    for t in range(1600):
        op=rng.choice([0,1,1,1,1,2,2,2,3,3,3,3])
        a=rng.choice([0,1,3,4,7,8,15,16,17,31,32,33,64,65,127,128])
        b=rng.getrandbits(32) if op==1 else rng.randrange(20)
        if t%16==15:
            op=4
        ops.append((op,a,b,int(rng.randrange(4)>0)))
    return "".join("%d %d %d %d\n"%row for row in ops)


def compare(d,gene,commands):
    src=generator.generate(*gene)
    term=v.extract(d,src)
    mask,split,k=gene
    v.require(term==dict(mask=mask,split=split,cutoff=k,release=True),"model","wrong program")
    header=f"{int(mask)} {int(split)} {k}\n"
    def invoke(cmd,stdin):
        p=sp.run(cmd,cwd=d,env={**os.environ,"LEAN_PATH":str(d)},text=True,
                 input=stdin,capture_output=True,timeout=120)
        v.require(p.returncode==0,"trace",(p.stderr+p.stdout)[:650])
        return p.stdout
    # Use the generated proof obligations even for a strategy not selected for timing.
    base={"mask":False,"split":False,"cutoff":0,"release":True}
    v.prove(d,v.challenge(base,term,v.STRONG),d)
    expect=invoke([v.LEAN,"-t0","-DwarningAsError=true","--run","Trace.lean"],header+commands)
    v.require(len(expect.splitlines())==len(commands.splitlines()),"trace","wrong number of responses")
    hashes={}
    for opt in ("-O0","-O3"):
        flags=[opt if t=="-O3" else t for t in v.FLAGS]
        v.run(d,[v.CC,*flags,"-c","src/ring.c","-o","ring.o"],"compile")
        v.run(d,["gcc",*v.GFLAGS,"tests/trace.c","ring.o","-o","probe"],"compile")
        got=invoke(["./probe"],commands)
        if got!=expect:
            for i,(a,b) in enumerate(zip(expect.splitlines(),got.splitlines(),strict=True)):
                if a!=b: raise RuntimeError(f"{gene} {opt}, operation {i}, expected {a}, saw {b}")
            raise RuntimeError("trace framing mismatch")
        hashes[opt]=v.fingerprint(d/"ring.o")
    return {"term":term,"objects":hashes,"trace_sha256":v.sha(expect.encode())}


def main():
    frozen=check_lock()
    commands=trace()
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        v.prepare(d)
        v.compile_core(d)
        shutil.copyfile(ROOT/"tests/Trace.lean",d/"Trace.lean")
        shutil.copyfile(ROOT/"tests/trace.c",d/"tests/trace.c")
        genes=generator.space(json.loads((ROOT/"policy.json").read_bytes())["search"])
        results=[compare(d,g,commands) for g in genes]
    v.require(len({r["trace_sha256"] for r in results})==1,"trace","strategies differed")
    print(v.encode(dict(authority=frozen,seed=SEED,count=len(commands.splitlines()),
                        input_sha256=v.sha(commands.encode()),results=results)).decode(),end="")


if __name__=="__main__":
    main()
