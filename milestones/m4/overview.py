#!/usr/bin/env python3
"""Fast readback of each screening trace and fresh analysis of the held-out data.

For proof checking and rebuilding executable hashes use m4.py replay.
"""
from pathlib import Path
import sys

from audit import ROOT, decision, digest, get, validate_pair
from review import frozen_pair
from validator import require, fingerprint


def summarize(ev):
    frozen,base,best,receipt=frozen_pair(ev)
    files=get(ev/"receipts.json")
    require(all(fingerprint(ev/key)==value for key,value in files.items()),
            "binding","modified evidence")
    recorded=get(ev/"result.json")
    hold=get(ev/"holdout.json")
    require(hold["freeze"]==digest(receipt)==recorded["freeze"] and
            digest(hold)==recorded["holdout"],"binding","wrong holdout")
    r=validate_pair(hold["raw"],base["build"],best["build"],frozen,hold["seed"],True)
    verdict=decision(r,best["build"]["text_bytes"],frozen)
    require(r==recorded["analysis"] and verdict==recorded["decision"],
            "binding","analysis or verdict changed")
    print(ev.name,"search seed",get(ev/"job.json")["seed"])
    print("    cutoff    noinline    unlikely    bytes    screen   final")
    for i in range(1,frozen["search"]["max_variants"]+1):
        row=get(ev/f"v{i}/record.json")
        k,split,hint=row["gene"]
        name="loop" if k==2**64-1 else ("bulk" if k==0 else str(k))
        score=f'{row["analysis"]["score"]:.3f}x' if row["status"]=="screened" else row["status"]
        print(f'v{i}  {name:>6}    {str(split):>8}    {str(hint):>8}    '
              f'{row["build"]["text_bytes"]:5}   {score:>7}   {"*" if i==best["index"] else ""}')
    print("Held-out comparison in ns per job")
    for k,t in [*r["by_case"].items(),("weighted",r)]:
        print(f'{k:>13}  {t["left_ns"]:10.2f}  {t["right_ns"]:10.2f}   '
              f'{t["score"]:.3f}x [{t["lower"]:.3f}, {t["upper"]:.3f}]')
    print(f'Worst slowdown upper bound {r["worst_upper"]:.3f}x')
    print(verdict["status"],", ".join(verdict["reasons"]),"\n")
    return hold["seed"]


if __name__=="__main__":
    paths=[Path(p) for p in sys.argv[1:]] or sorted((ROOT/"evidence").glob("0?"))
    seeds=[summarize(ev) for ev in paths]
    require(len(seeds)==len(set(seeds)),"binding","repeated holdout seed")
