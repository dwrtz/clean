"""Run the original mutation suite against incremental and independent projects."""
import copy
import tempfile
import time
from pathlib import Path

from verify import Session, kernel, check, inputs, cold, prove
import test_numeric
from rank import schedule, check_order


def selection():
    r = dict(order=["incumbent","slow","middle","fast"],
             attempts={k:dict(tested=True,verified=False) for k in ("incumbent","slow","middle","fast")},
             screen=[dict(seed=1,task="a",order=["fast","slow","middle","incumbent"],
                          ns=dict(fast=1,slow=4,middle=2,incumbent=5))],
             policy=dict(screen=1,tasks=["a"]), exhaustive=False,proof_order=[])
    for name in schedule(r):
        r["proof_order"].append(name)
        r["attempts"][name].update(proof_seconds=1,verified=name!="fast")
    check(r["proof_order"]==["incumbent","fast","middle"],"failed proof did not advance")
    check_order(r)
    check(list(schedule(r,True))[-1]=="slow","missing exhaustive proof")
    r["attempts"]["incumbent"]["verified"]=False
    check(list(schedule(r))==["incumbent"],"failed incumbent")
    test_numeric.rejected(lambda: check_order(r))


def run(session, folder, slow):
    def attempt(root,m,q,expected=None,change=None,native=False):
        m = copy.copy(m)
        m.owner = dict(m.owner)
        if change:
            name,before,after = change
            if name in m.owner:
                m.owner[name] = m.owner[name].replace(before.encode(),after.encode(),1)
        data = inputs(m,q)
        if change and name not in m.owner:
            if name=="Proposal.lean":
                name="Certificate.lean"
            check(before.encode() in data[name],"missed mutation")
            data[name]=data[name].replace(before.encode(),after.encode(),1)
        try:
            if slow:
                cold(root,data,False)
                proof = prove.verify(root,time.monotonic()+90)
            else:
                proof = session.verify(root,m,q,time.monotonic()+90,data)
            log = (root/"proof.log").read_text()
            good = proof["ok"]
        except ValueError as exc:
            if expected=="wrong proposition" and not slow:
                expected="changed owner or certificate"
            log = str(exc)
            good = False
        check(good==(expected is None) and (root/"proof/verified").exists()==good and
              (not expected or expected in log), root.name+" "+log[-700:])
        print("cold" if slow else "session", "rejected" if expected else "accepted",
              root.name,expected or "",flush=True)
    test_numeric.tests(folder,attempt)


def cache_tests(session,folder):
    m=kernel.Numeric(prove.ROOT/"examples/numeric/matrix",[])
    q=m.pool["lanes"]
    data=inputs(m,q)
    deadline=time.monotonic()+90
    key=session.prepare(data,m.flags,deadline)
    count=len(session.caches)
    check(session.prepare(data,m.flags,deadline)==key and len(session.caches)==count,"cache miss")
    check(session.prepare(data,m.flags+["-g"],deadline)!=key,"arithmetic key")
    alt={**data, "Goal.lean":data["Goal.lean"]+b"\n"}
    check(session.prepare(alt,m.flags,deadline)!=key,"owner key")
    (session.modules/"Shadow.olean").write_bytes(b"wrong")
    test_numeric.rejected(lambda: session.prepare(data,m.flags,deadline))
    (session.modules/"Shadow.olean").unlink()
    session.caches[key][0].write_bytes(b"stale")
    test_numeric.rejected(lambda: session.verify(folder/"bad",m,q,deadline))
    check(not (folder/"bad/proof/verified").exists(),"stale receipt")
    session.base[0].write_bytes(b"bad library")
    test_numeric.rejected(lambda: session.prepare(data,m.flags,deadline))
    print("Rejected stale cached objects and shadow imports")


if __name__=="__main__":
    import sys
    selection()
    with tempfile.TemporaryDirectory() as tmp, Session() as sess:
        root=Path(tmp)
        run(sess,root/"fast",False)
        cache_tests(sess,root)
        if "--cold" in sys.argv:
            run(sess,root/"cold",True)
