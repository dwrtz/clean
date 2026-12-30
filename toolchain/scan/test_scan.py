"""Positive search, semantic mutations with refreshed manifests, native fuzz and replay."""
from argparse import Namespace
from copy import deepcopy
from pathlib import Path
import os
import tempfile
import time

import agent
import ir
import prove
import synth
from ir import X, check

PROJECT = prove.ROOT/"examples/scan"


def rejected(fn, what):
    try:
        fn()
    except ValueError as err:
        check(what in str(err),str(err))
    else:
        raise AssertionError("unexpected acceptance: "+what)


def mutations(tmp, a, owner):
    reach = 1
    _, b, edits = synth.propose(a,[10])[1]
    check(b[0].guard is not None and any(e[0]=="push" for e in edits)
          and any(e[0]=="merge" for e in edits),"missing structural edits")

    def test(name, expected, graph=b, change=None, rules=edits):
        d = tmp/name
        src = prove.prepare(d,owner,a,graph,rules,reach)
        if change:
            f,before,after = change
            data = (src/f).read_text()
            check(before in data, "mutation missed "+name)
            (src/f).write_text(data.replace(before,after,1))
        # Re-pin all changed files, including internally consistent bad SSA.
        prove.recipe(src)
        result = prove.verify(d,time.monotonic()+90)
        log = (d/"proof.log").read_text()
        check(not result["ok"] and expected in log, name+" failed incorrectly\n"+log[:800])
        print("rejected",name,expected,flush=True)

    test("lane", "candidate C round trip", change=("kernel.h",", 15)",", 14)"))
    test("tail", "candidate C round trip", change=("kernel.h","i < end","i + 1 < end"))
    test("weaker","wrong proposition",change=("Proposal.lean","theorem accepted :",
         "theorem accepted : True := trivial\ntheorem different :"))
    test("owner","scalar input differs from independent goal",
         change=("Goal.lean",".lit 17",".lit 18"))
    bad = deepcopy(b)
    bad[0].code[0] = ("load",2)
    test("overread","invalid candidate loads",bad)
    bad = deepcopy(b)
    bad[0].guard = 0
    test("skipped-carry","skipped state",bad)
    bad = deepcopy(b)
    bad[0].code[2] = ("sub",0,3)
    test("forward-reference","invalid candidate loads",bad)
    bad = deepcopy(b)
    bad[0].code[2] = ("add",0,1)
    test("wrong-operator","candidate sinks or order",bad)
    test("sink-permutation","candidate sinks or order",b[::-1])
    test("invalid-factor","unjustified expression rewrite",rules=[
        ("merge","eq",X,X,X),*edits])
    rejected(lambda: ir.parse_scalar(owner["scalar.h"].decode()+"// unknown\n"),"unsupported syntax")
    rejected(lambda: ir.parse_scalar(owner["scalar.h"].decode().replace("p[i]","p[i + 2]")),
             "read outside window")


def native(tmp):
    # Exercise all operations, including non-Boolean masks and two delayed
    # stream inputs. Compare with independent-pass scalar recomputation.
    y = ("load",2)
    terms = [("sum",(op,X,y)) for op in ir.NEON]
    terms += [("maximum",("pick",X,("delay",240,y),("delay",27,X))),
              ("minimum",("pick",X,("mul",y,X),("lit",120)))]
    a = [ir.lower([out],False,reverse=True) for out in terms]
    src = ir.render(2,a)
    check(ir.parse_scalar(src)==(2,a),"scalar round trip")
    d = tmp/"native"
    folder = d/"input"
    folder.mkdir(parents=True)
    (folder/"test.c").write_bytes((prove.HERE/"test.c").read_bytes())
    (folder/"kernel.h").write_text(ir.render(2,[ir.lower(terms)]))
    (folder/"oracle.h").write_text(src.replace("void scan(","void oracle("))
    check(agent.build(d,os.environ.get("CC","clang"),agent.flags(a),time.monotonic()+90),
          (d/"test.log").read_text())
    print("all native operations and sanitizer passed",flush=True)


def repeat(tmp,job,run):
    archive = tmp/"pack"
    agent.pack(job,archive,run)
    check(agent.replay(PROJECT,archive)==run,"archive replay")

    def corrupt(path,what):
        data = path.read_bytes()
        path.write_bytes(data+b" ")
        rejected(lambda: agent.replay(PROJECT,job),what)
        path.write_bytes(data)

    corrupt(job/"incumbent/input/kernel.h","changed source")
    corrupt(job/"synthesized/test","changed binary")
    corrupt(job/"incumbent/proof.log","changed proof log")
    corrupt(job/"run.json","changed run")
    incomplete = deepcopy(run)
    incomplete["confirmation"].pop()
    rejected(lambda: agent.optimize.decide(incomplete),"incomplete timing")
    stale = deepcopy(run)
    stale["confirmation"][0]["seed"] = stale["screen"][0]["seed"]
    rejected(lambda: agent.optimize.decide(stale),"holdout reused")
    print("rejected stale source, binary, proof, run, incomplete timings and seed reuse",flush=True)


def main():
    owner = agent.capture(PROJECT)
    _, a = ir.parse_scalar(owner["scalar.h"].decode())
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        native(tmp)
        mutations(tmp,a,owner)
        job = tmp/"run"
        job.mkdir()
        control = tmp/"control.h"
        control.write_text(owner["oracle.h"].decode().replace("void oracle(","void scan("))
        args = Namespace(budget=240,project=PROJECT,target=agent.TARGET,candidate=[control])
        run = agent.experiment(args,job)
        check(run["feedback"]==[10] and not run["attempts"]["probe"]["verified"],"missed witness")
        check(run["attempts"]["control0"]["tested"] and not run["attempts"]["control0"]["verified"],
              "incorrect handling of test-only control")
        for name in ("incumbent","synthesized","pushed","shared","independent"):
            check(run["attempts"][name]["verified"], "unproved: "+name)
        repeat(tmp,job,run)


if __name__=="__main__":
    main()
