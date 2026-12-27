"""Deterministic, isolated calls at uneven ownership and collision boundaries."""
import json
from itertools import product
from pathlib import Path
from random import Random
from .differential import compare

ROOT = Path(__file__).resolve().parents[1]
M = (1 << 64) - 1
EDGES = [0, 1, 63, 64, 65, 2**32-1, 2**32, 2**63, M-1, M]
PERMITS = list(product([False, True], repeat=2))


def pair():
    for a, b in product([[], [0], [M, 1], EDGES], repeat=2):
        d = {"s.a":a.copy(), "s.b":b.copy()}
        for x in EDGES:
            for p in PERMITS:
                yield "replace", dict(d, x=x), p
        yield "drop", d, ()


def layouts(rng):
    # Include both reachable capacities and noncanonical valid records.
    # All physical slots, even those behind empty keys, hold defined values.
    yield [], []
    for n in (1,2,3,4,6,7,8,14,15,16,23,30,31,32,63,64,127):
        limit = n//2
        dst = 2*n+1
        orders = [
            [],
            [j*n-1 for j in range(1,limit+1)],         # Wrap in the current array.
            [j*dst-1 for j in range(1,limit+1)],       # Wrap while migrating.
            [M-j*n for j in range(max(0,limit-1))],    # One insertion from the threshold.
            rng.sample(range(1,2**32),limit),
        ]
        for order in dict.fromkeys(map(tuple,orders)):
            keys = [0]*n
            vals = [rng.getrandbits(64) for _ in range(n)]
            for k in order:
                spot = next((k%n+d)%n for d in range(n) if not keys[(k%n+d)%n])
                keys[spot] = k
                vals[spot] = rng.choice(EDGES)
            validate(keys,vals)
            yield keys,vals


def validate(keys,vals):
    n = len(keys)
    seen = set()
    for i,k in enumerate(keys):
        if k:
            if k in seen or not 0 < k <= M:
                raise ValueError("invalid occupied key")
            seen.add(k)
            for d in range((i-k%n)%n):
                if not keys[(k%n+d)%n]:
                    raise ValueError("key follows a vacancy")
    if len(seen) > n//2 or len(vals)!=n or any(not 0 <= x <= M for x in vals):
        raise ValueError("invalid table")


def table():
    rng = Random(99125)
    for keys, vals in layouts(rng):
        n = len(keys)
        occupied = [x for x in keys if x]
        d = {"t.keys":keys, "t.values":vals, "t.cap":n, "t.used":len(occupied)}
        # Deliberately include matching and missing keys at the end of both
        # circular arrays, under every allocation schedule.
        queries = EDGES + [rng.getrandbits(64)]
        if n:
            queries += [n, (n+1)*n-1, (n+1)*(2*n+1)-1]
        if occupied:
            queries += [occupied[0], occupied[-1], rng.choice(occupied)]
        for k in sorted(set(queries)):
            for p in PERMITS:
                yield "table_put", dict(d, k=k, v=M-k), p
            yield "table_get", dict(d, k=k, out=[M,0,1,23]), ()
        yield "table_destroy", d, ()


def main():
    reports = {}
    for name,make in [("pair",pair),("table",table)]:
        d = ROOT/("fixtures" if name=="pair" else "projects")/name
        out = ROOT/"evidence"/name
        result = compare(d, list(make()), out/"unit.o")
        dig = result["sha256"]
        if (dig["ir"] != dig["lean"] or not dig["ir_visible"] == dig["O0"] == dig["O3"] or
            dig["O3_object"] != json.loads((out/"receipt.json").read_text())["artifacts"]["unit.o"] or
            result["issued"] != result["released"] + result["cleaned_up"] or
            min(result["denials"]["1"],result["denials"]["2"]) < 1):
            raise ValueError(name)
        reports[name] = result
    print(json.dumps(reports,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
