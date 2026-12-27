#!/usr/bin/env python3
"""Quantify file-level transfer from the M4 archive without counting generated evidence."""
from pathlib import Path
import re
import difflib
import json
import hashlib
import sys

HERE=Path(__file__).resolve().parent
groups={
    "control":["m5.py","audit.py","review.py","bench/measure.py","overview.py"],
    "validation":["validator.py","frontend.py","generator.py","challenge.lean.in"],
    "proof":["lean/Loops.lean","lean/Ownership.lean","lean/Layout.lean","lean/Ring.lean",
             "lean/Flow.lean","lean/History.lean"],
    "native":["baseline/ring.c","src/ring.h","src/allocator.c","tests/native.c",
              "tests/libc.c","bench/timing.c"],
}
def measure(m4):
    stats={}
    for group,paths in groups.items():
        entries={}
        for name in paths:
            prev=name.replace("m5.py","m4.py").replace("ring.c","vec.c").replace("ring.h","vec.h")
            old=m4/prev
            new=HERE/name
            prior=old.read_bytes() if old.is_file() else b""
            raw=new.read_bytes()
            a=[x for x in prior.splitlines() if x.strip()]
            b=[x for x in raw.splitlines() if x.strip()]
            shared=sum(r.size for r in difflib.SequenceMatcher(None,a,b,autojunk=False).get_matching_blocks())
            entries[name]=dict(unchanged=raw==prior,lines=len(raw.splitlines()),nonempty=len(b),
                matched_nonempty=shared,prior=hashlib.sha256(prior).hexdigest() if prior else None,
                current=hashlib.sha256(raw).hexdigest(),
                theorems=len(re.findall(rb"^theorem ",raw,re.MULTILINE)))
        stats[group]={k:sum(d[k] for d in entries.values())
                      for k in ("lines","nonempty","matched_nonempty","theorems")}
        stats[group]["files"]=entries
    return stats


if __name__=="__main__":
    if len(sys.argv)!=2 or not (Path(sys.argv[1])/"m4.py").is_file():
        raise SystemExit("Pass the path to the extracted clv4 root")
    print(json.dumps(measure(Path(sys.argv[1])),sort_keys=True,indent=2))
