#!/usr/bin/env python3
"""Rebind both runnable folders to their measured objects and to a common proof."""
import argparse
from pathlib import Path
import tempfile

from audit import check_lock, get
import validator as v


def check(output):
    check_lock()
    ev=v.ROOT/"evidence"/"01"
    saved=get(v.ROOT/"contrasts"/"01.json")
    results=get(v.ROOT/"validation"/"differential.json")
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        v.prepare(d)
        terms=[]
        for arm,name in [("left","masked"),("right","selected")]:
            folder=v.ROOT/name
            for f in ("ring.h","allocator.c"):
                v.require(v.fingerprint(folder/f)==v.fingerprint(v.ROOT/"src"/f),"binding","ABI drift")
            raw=(folder/"ring.c").read_bytes()
            row=get(ev/saved[arm]["label"]/"record.json")
            term=v.extract(d,raw)
            v.require(term==row["term"] and v.sha(raw)==row["source"],"binding","submission mismatch")
            terms.append(term)
            v.run(d,[v.CC,*v.FLAGS,"-c","src/ring.c","-o","ring.o"],"compile")
            trace=next(x for x in results["results"] if x["term"]==term)
            v.require(v.fingerprint(d/"ring.o")==row["build"]["object"]==
                      saved[arm]["object"]==trace["objects"]["-O3"],"binding","wrong executable")
        proof=v.challenge(*terms,v.STRONG)
        v.prove(d,proof)
        generated=(d/"Checked.lean").read_bytes()
        if output:
            with output.open("xb") as f:
                f.write(generated)
        else:
            v.require(generated==(v.ROOT/"validation"/"Comparison.lean").read_bytes(),
                      "binding","stale mask-to-hybrid proof")
    print("PASS  Both source trees match the measurement and trace objects. Lean checked equivalence.")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path)
    check(ap.parse_args().out)
