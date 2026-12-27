#!/usr/bin/env python3
"""Compare the exact modulo loop, masked loop and selected C objects."""
import argparse
from pathlib import Path
import tempfile
from audit import get, submission
from review import frozen_pair
import validator as v


def main(ev):
    policy,base,best,_=frozen_pair(ev)
    variants=[get(ev/f"v{i}/record.json") for i in range(1,policy["search"]["max_variants"]+1)]
    mask=next(r for r in variants if r["gene"]==[True,False,0])
    for label,row in [("modulo",base),("mask",mask),("finalist",best)]:
        folder="base" if not row["index"] else f'v{row["index"]}'
        raw=submission(ev/folder/"submission")
        with tempfile.TemporaryDirectory() as td:
            d=Path(td)
            v.prepare(d)
            v.require(v.extract(d,raw)==row["term"],"binding","term drift")
            v.run(d,[v.CC,*v.FLAGS,"-c","src/ring.c","-o","ring.o"],"compile")
            obj=v.fingerprint(d/"ring.o")
            v.require(obj==row["build"]["object"],"binding","different object")
            print(label,row["gene"],obj)
            print(v.run(d,["nm","--print-size","--size-sort","ring.o"],"symbols"))
            print(v.run(d,["objdump","-dr","-M","intel","ring.o"],"assembly"))


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory",type=Path)
    main(ap.parse_args().directory.resolve())
