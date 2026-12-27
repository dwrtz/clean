#!/usr/bin/env python3
"""Disassemble exactly the admitted build and its incumbent from the third run."""
from pathlib import Path
import tempfile
from validator import ROOT, run, prepare, fingerprint, require, CC, FLAGS
from audit import get


def main():
    ev=ROOT/"evidence"/"03"
    idx=get(ev/"freeze.json")["finalist"]
    require(get(ev/"result.json")["decision"]["status"]=="local_pass","binding","unselected run")
    for arm in ["base",f"v{idx}"]:
        with tempfile.TemporaryDirectory() as td:
            d=Path(td)
            prepare(d)
            raw=(ev/arm/"submission/vec.c").read_bytes()
            (d/"src/vec.c").write_bytes(raw)
            run(d,[CC,*FLAGS,"-c","src/vec.c","-o","vec.o"],"compile")
            obj=fingerprint(d/"vec.o")
            require(obj==get(ev/arm/"record.json")["build"]["object"],"binding","object mismatch")
            print(arm,obj)
            print(run(d,["nm","--print-size","--size-sort","vec.o"],"symbols"))
            print(run(d,["objdump","-dr","-M","intel","vec.o"],"assembly"))


if __name__=="__main__":
    main()
