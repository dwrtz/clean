"""Source and plan attacks regenerate all CLean digests before verification."""
import copy
from pathlib import Path
import tempfile
import time
import subprocess
import os
from model import Model, Schedule, generate, parse
from verify import ROOT, Session, inputs, check, agent, cold, prove


def check_case(s,root,m,k,edit=None,problem=None):
    q=m.pool[k] if isinstance(k,str) else k
    data=inputs(m,q)
    if edit:
        orig=data["kernel.h"]
        data["kernel.h"]=orig.replace(edit[0].encode(),edit[1].encode(),1)
        check(orig!=data["kernel.h"],"missed mutation "+root.name)
        problem="scheduled C round trip"
    try:
        proof=s.verify(root,m,q,time.monotonic()+120,data)
        log=(root/"proof.log").read_text()
        ok=proof["ok"]
    except ValueError as e:
        log=str(e)
        ok=False
    check(ok==(problem is None) and (root/"proof/verified").exists()==ok and
          (not problem or problem in log),root.name+" "+log[-600:])
    if ok:
        check(agent.build(root,os.environ.get("CC","clang"),m.flags,time.monotonic()+90),
              (root/"test.log").read_text()[-800:])
    print("certified" if ok else "rejected",root.name,flush=True)


def run(s,t):
    crosses=Model(ROOT/"examples/numeric/distances")
    for key in crosses.pool:
        check_case(s,t/key,crosses,key)
    for name,kind,a,b in [
        ("upper","depth","vget_high_u8(diff)","vget_low_u8(diff)"),
        ("overread","depth","i2 >= 16","i2 >= 15"),
        ("bad-arm","dispatch","vabdq_u8","vaddq_u8"),
        ("threshold","dispatch","d[2] < 32","d[2] <= 32"),
        ("drop-worker","workers","cut, d[0]","cut + 1, d[0]")]:
        check_case(s,t/name,crosses,kind,(a,b))
    m=Model(ROOT/"examples/graphs/center")
    for key in m.pool:
        check_case(s,t/("map-"+key),m,key)
    for name,kind,a,b in [
        ("alias","interleaved","buf[x][2] =","buf[x][1] ="),
        ("fold","fused","acc + buf[2][j]","acc - buf[2][j]"),
        ("tile","fused","inner += 8","inner += 9"),
        ("race","workers","cut, R","cut - 1, R"),
        ("missing-join","workers","pthread_join(thread, NULL)","0"),
        ("lost-plane","dispatch","1 * R + r","0 * R + r")]:
        check_case(s,t/name,m,kind,(a,b))
    for name,spec in [("nested","maps,fuse,cell,24,16,1"),
                      ("dead-arm","if:rows:1:panel:plain"),("wrong-axis","depth,32,4,1")]:
        bad=Schedule(spec,2)
        o=copy.copy(m)
        o.sources={**m.sources,bad:generate(m.spec,[bad],False)[0]}
        check_case(s,t/name,o,bad,problem="illegal schedule or dispatch arm")
    for name,txt in [("cycle","add 0 0\noutput 0"),("future","constant 2\nsum 2\noutput 0"),
                     ("missing","read 1 here\noutput 1"),("outside","read 6 east\noutput 0")]:
        o=copy.copy(m)
        o.spec=parse(txt)
        o.owner={**m.owner,"Goal.lean":("open CLean.Graph\ndef requested : Spec := "+o.spec+"\n").encode()}
        check_case(s,t/name,o,"incumbent",problem="invalid storage dependency or output")
    for name,bad in [("workers",Schedule("maps,fuse,cell,32,8,2",1)),
                     ("injection",Schedule("if:rows:1:plain:plain\n",2))]:
        try:
            bad.lean()
        except ValueError:
            continue
        raise AssertionError(name)
    out=t/"cold"
    cold(out,inputs(crosses,crosses.pool["dispatch"]),True)
    check(prove.verify(out,time.monotonic()+120)["ok"],"cold dispatch failed")
    print("Cold dispatch and worker limit checked")


if __name__=="__main__":
    with Session(True) as session,tempfile.TemporaryDirectory() as d:
        run(session,Path(d))
