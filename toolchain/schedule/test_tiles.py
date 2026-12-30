"""Exercise the public verifier with refreshed, self-consistent schedule projects."""
from copy import deepcopy
import os
from pathlib import Path
import tempfile
import time

import tiles
import tune
from tiles import Plan, agent, check, prove

EXAMPLES = prove.ROOT / "examples"


def verify(root, project, q, error=None, change=None, edit=None):
    inputs = tiles.capture(EXAMPLES/project)
    reach, a, b = tiles.parse(inputs)
    if edit:
        edit(b)
    # Bypass the Python legality filter, including for invalid witnesses.
    src = tiles.prepare(root, inputs, reach, a, b, q)
    if change:
        name, before, after = change
        data = (src/name).read_text()
        check(before in data, "mutation missed "+root.name)
        (src/name).write_text(data.replace(before, after, 1))
    tiles.recipe(src)
    result = prove.verify(root, time.monotonic()+150)
    log = (root/"proof.log").read_text()
    if error:
        check(not result["ok"] and error in log and not (root/"proof/verified").exists(),
              root.name+" failed for the wrong reason\n"+log[-900:])
        print("rejected", root.name, error, flush=True)
    else:
        check(result["ok"], log[-1200:])
        q.validate(b)
        check(agent.build(root, os.getenv("CC","clang"), agent.flags(a), time.monotonic()+90),
              (root/"test.log").read_text())
        print("verified and sanitized", root.name, flush=True)


def mutations(tmp):
    project = "transfer/words"
    q = Plan((0,1), True, True)
    for label, plan, reason in [
        ("empty", Plan(()), "invalid tile extent"),
        ("duplicate", Plan((0,0)), "tile omits or duplicates a block"),
        ("swapped-carry", Plan((1,0),True), "reordered history update"),
    ]:
        verify(tmp/label, project, plan, reason)
    # Test an over-wide tile with the smaller, stateless graph so the
    # rejection doesn't spend most of its time rendering nine large blocks.
    verify(tmp/"oversized", "transfer/luma", Plan(tuple(range(9))), "invalid tile extent")

    def overread(b):
        b.code[0] = ("load", 1)

    verify(tmp/"bad-load", project, q, "out of bounds load", edit=overread)
    for label, before, after in [
        ("short-prologue", "if (end >= 32)", "if (end >= 31)"),
        ("early-lookahead", "end - i >= 64", "end - i >= 63"),
        ("wrong-rotation", "curv0 = nextv0;", "curv0 = nextv1;"),
        ("register-crossing", "vceqq_u8(v0, v8)", "vceqq_u8(v1, v8)"),
        ("lost-update", "d11 = v81;", ""),
        ("replayed-drain", "\n            i += 32;", ""),
        ("short-tail", "i < end", "i + 1 < end"),
    ]:
        verify(tmp/label, project, q, "scheduled C round trip", ("kernel.h",before,after))
    verify(tmp/"weak", project, q, "wrong proposition",
           ("Proposal.lean","theorem accepted :","theorem accepted : True := trivial\ntheorem other :"))


def grouping():
    _,_,b = tiles.parse(tiles.capture(EXAMPLES/"transfer/words"))
    custom = tiles.candidates(b, ["0,1,2+pipeline+interleave"])
    check(list(custom.values())==[tiles.BASE,Plan((0,1,2),True,True)], "custom schedule")
    for plan in ("", "1,0", "0,0", "0", "0+prefetch", "0+pipeline+pipeline"):
        try:
            tiles.candidates(b, [plan])
        except ValueError:
            continue
        raise AssertionError("unexpected acceptance of "+repr(plan))
    run = {"order":["incumbent","same","other"], "aliases":{"same":"incumbent"},
           "attempts":{k:dict(tested=True, artifact=h, verified=k!="same")
                       for k,h in [("incumbent","a"),("same","a"),("other","b")]}}
    before = deepcopy(run)
    check(tune.scored(run)["order"]==["incumbent","other"] and run==before, "alias scoring")
    run["aliases"] = {}
    try:
        tune.scored(run)
    except ValueError as e:
        check("different executable" in str(e), str(e))
    else:
        raise AssertionError("allowed duplicate executable")


if __name__=="__main__":
    grouping()
    with tempfile.TemporaryDirectory() as t:
        tmp = Path(t)
        verify(tmp/"nested", "scan", Plan((0,1,2),True,True))
        verify(tmp/"interchange", "transfer/luma", Plan(tiles.interchange(2,4),True,True))
        mutations(tmp)
