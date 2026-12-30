"""All matrix loop permutations, fresh manifests, two independent inputs."""
import os
from pathlib import Path
import tempfile
import time

from product import Order, Product, recipe
from tiles import agent, check, prove

PROJECT = prove.ROOT/"examples/schedules/product"


def test(tmp, model, plan, name, reason=None, change=None):
    root = tmp/name
    src = model.prepare(root, plan)
    if change:
        f,before,after = change
        s = (src/f).read_text()
        check(before in s, "missed "+name)
        (src/f).write_text(s.replace(before,after,1))
    recipe(src)
    proof = prove.verify(root,time.monotonic()+90)
    log = (root/"proof.log").read_text()
    if reason:
        check(not proof["ok"] and reason in log and not (root/"proof/verified").exists(),
              name+" failed incorrectly\n"+log[-720:])
        print("rejected",name,reason,flush=True)
    else:
        check(proof["ok"], log)
        check(agent.build(root,os.getenv("CC","clang"),model.flags,time.monotonic()+60),
              (root/"test.log").read_text())
        print("verified and sanitized",plan.axes,flush=True)


if __name__=="__main__":
    model = Product(PROJECT,[])
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        for name,plan in model.pool.items():
            test(tmp,model,plan,name)
        test(tmp,model,Order("ikk"),"duplicate-axis","axes must form a permutation")
        test(tmp,model,Order("ji"),"missing-axis","axes must form a permutation")
        for name,before,after in [("stride","k*cols+j","k*inner+j"),("overread","k < inner","k <= inner"),
                                  ("reset","out[h] = 0","out[h] = 1"),("omit","out[i*cols+j] +=","out[i*cols+j] =")]:
            test(tmp,model,Order("ikj"),name,"matrix C round trip",("kernel.h",before,after))
        test(tmp,model,Order("kji"),"spec","wrong scalar specification",
             ("Goal.lean","(dims k))","(dims i))"))
