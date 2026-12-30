"""End-to-end refreshed-manifest counterexamples. Parser filters are bypassed."""
from copy import copy
from pathlib import Path
import os
import tempfile
import time

from kernel import (Numeric, Schedule, Spec, agent, check, generate, parse_plan, parse_scalar,
                    prove, recipe, search)


def verify(root, m, q, expected=None, change=None, native=False):
    src = m.prepare(root,q)
    if change:
        name,old,new = change
        f = src/name
        text = f.read_text()
        check(old in text,"missed "+root.name)
        f.write_text(text.replace(old,new,1))
    recipe(src)
    proof = prove.verify(root,time.monotonic()+120)
    log = (root/"proof.log").read_text()
    if expected:
        check(not proof["ok"] and expected in log and not (root/"proof/verified").exists(),
              root.name+" failed unexpectedly\n"+log[-850:])
        print("rejected",root.name,expected,flush=True)
    else:
        check(proof["ok"], log[-850:])
        if native:
            check(agent.build(root,os.getenv("CC","clang"),m.flags,time.monotonic()+90),
                  (root/"test.log").read_text()[-600:])
        print("certified",root.name,flush=True)


def rejected(fn):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError("unexpected acceptance")


def fixture(m,s,edits):
    obj = copy(m)
    obj.owner = dict(m.owner)
    obj.spec = s
    plans = [Schedule(())] + [parse_plan(s,e,False) for e in edits]
    obj.sources = dict(zip(plans,generate(s,plans)))
    obj.owner["Goal.lean"] = ("open CLean.Numeric\ndef requested : Spec := "+s.lean()+"\n").encode()
    obj.header = obj.owner["scalar.h"] = obj.sources[plans[0]]
    check(parse_scalar(obj.header.decode())==s,"reader")
    return obj,plans[1:]


def tests(tmp, verify=verify):
    m = Numeric(prove.ROOT/"examples/numeric/matrix",[])
    for bad in ["rows=1","tile=32x0","tile=64x128","reg=0","reg=3+neon",
                "reg=8+neon+reg=5","inline","pack","reduce=0"]:
        rejected(lambda: parse_plan(m.spec,bad))
    rejected(lambda: parse_scalar(m.header.decode().replace("i2]", "i2+1]")))
    q = m.pool["combined"]
    verify(tmp/"packed",m,q,native=True)
    for label,before,after in [
        ("overread","xe - i1 >= 16","xe - i1 >= 15"),
        ("stride","i2 * s[1]","i2 * s[0]"),
        ("panel","[i2 - kb][i1 - xb]","[i2 - kb][i1 - xb + 1]"),
        ("lookahead","i2 + 1 < ke","i2 + 1 <= ke"),
        ("tail","i1 < xe; ++i1) {\n                    uint32_t acc",
                "i1 + 1 < xe; ++i1) {\n                    uint32_t acc"),
        ("lane","vget_high_u16(z)","vget_low_u16(z)"),
        ("reset"," + i1] = 0;"," + i1] = 1;")]:
        verify(tmp/label,m,q,"scheduled C round trip",("kernel.h",before,after))
    verify(tmp/"wrong-scalar",m,m.pool["lanes"],"scalar C round trip",
           ("scalar.h","i0 * s[0]","i0 * s[1]"))
    verify(tmp/"different-goal",m,m.pool["lanes"],"scalar graph differs from owner",
           ("Goal.lean",".dot",".squared"))
    verify(tmp/"premise",m,m.pool["lanes"],"wrong proposition",
           ("Proposal.lean","theorem accepted :","theorem accepted (h : False) : True := h.elim\ntheorem other :"))
    bad = parse_plan(m.spec,"rows=0,0+rows=0",False)
    verify(tmp/"duplicate",m,bad,"illegal scheduling step")

    # Rectangular fixture with multiple reduction axes. The identical
    # interchange is legal for exact sums and illegal for strict floats.
    fields = ((0,),1,(2,3),4,((1,0,False),(4,1,False)),((0,2,False),(2,0,False),(3,3,False)))
    fp = Spec("binary32",*fields)
    f,plans = fixture(m,fp,["reduce=3,2","reduce=3,2+reduce=2,3","tile=32x4+pack",
                            "reg=4+neon+pipe"])
    for label,plan in zip(["reassociated","hidden-step","dependent-panel"],plans):
        rejected(lambda: parse_plan(fp,{"reassociated":"reduce=3,2","hidden-step":
                 "reduce=3,2+reduce=2,3","dependent-panel":"tile=32x4+pack"}[label]))
        verify(tmp/label,f,plan,"illegal scheduling step")
    verify(tmp/"contraction",f,plans[3],"scheduled C round trip",
           ("kernel.h","vaddq_f32(acc[g], vmulq_f32(ca[g], cb[g]))","vfmaq_f32(acc[g], ca[g], cb[g])"))
    integer,plans = fixture(m,Spec("dot",*fields),["reduce=3,2"])
    verify(tmp/"reordered",integer,plans[0])
    strided = Spec("dot",(0,),1,(),2,((1,1,False),),((2,0,False),))
    f,plans = fixture(m,strided,["reg=8+neon"])
    verify(tmp/"gather",f,plans[0],"illegal scheduling step")


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as d:
        tests(Path(d))
