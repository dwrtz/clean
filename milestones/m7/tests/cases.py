"""Cross-check isolated calls at the transition between empty, full and growing."""
from pathlib import Path
from random import Random
import json
from .differential import compare

ROOT = Path(__file__).resolve().parents[1]
M = (1<<64)-1
LIMIT = M//8
EDGES = [0,1,2,7,2**32-1,2**32,2**63,M-1,M]


def probe():
    for n in [0,1,2,4,8,32]:
        for v in EDGES:
            for permit in [False,True]:
                d = {"s.mem":[v]*n}
                yield "replace",dict(d,x=M-v),permit
                yield "drop",d,permit


def stack():
    rng = Random(7021)
    for n in [*range(17),31,32,33,63,64,127]:
        for length in range(n+1):
            old = [rng.getrandbits(64) for _ in range(n)]
            d = {"s.data":old,"s.len":length,"s.cap":n}
            for p in [False,True]:
                for x in [0,rng.choice(EDGES),rng.getrandbits(64)]:
                    yield "push",dict(d,x=x),p
                yield "pop",dict(d,out=[M,23,7]),p
                yield "destroy",d,p


def counters():
    rng = Random(7121)
    for n in [*range(20),31,32,33,63,64,127,128]:
        for old in [[M]*n,[M-1]*n,[rng.getrandbits(64) for _ in range(n)]]:
            d = {"c.bins":old, "c.width":n}
            for p in [False,True]:
                yield "destroy",d,p
                for i in sorted({0,n//2,max(0,n-1),n,n+1,n+10,2*n+7,LIMIT-1,LIMIT,M}):
                    # Exercise the largest legal request only under injected failure.
                    if i != LIMIT-1 or not p:
                        yield "bump",dict(d,i=i),p
                    yield "lookup",dict(d,i=i),p


def main():
    reports = {}
    for name,make in [("probe",probe),("stack",stack),("counters",counters),("loop",counters)]:
        d = ROOT/("fixtures" if name=="probe" else "projects")/name
        out = ROOT/"evidence"/name
        result = compare(d, list(make()), out/"unit.o")
        dig = result['sha256']
        if (dig['ir'] != dig['lean'] or not dig['ir_visible']==dig['O0']==dig['O3'] or
            dig['O3_object'] != json.loads((out/"receipt.json").read_text())['artifacts']['unit.o'] or
            result['issued'] != result['released'] + result['cleaned_up']):
            raise ValueError(name)
        reports[name] = result
    for key in ("cases","ir_visible","O3"):
        if reports["loop"]["sha256"][key] != reports["counters"]["sha256"][key]:
            raise ValueError("observable disagreement between copy methods")
    print(json.dumps(reports,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
