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
    # Include valid input states beyond the powers of two created by this API.
    yield [], []
    for depth in (1, 2, 3, 4, 8, 16):
        n = 64 * depth
        for style in ("empty", "skew", "full", "random", "random"):
            keys = [0] * n
            values = [rng.getrandbits(64) for _ in range(n)]
            for bucket in range(64):
                length = (0 if style == "empty" else depth if style == "full" else
                          depth * (bucket in [0,1,63]) if style == "skew" else rng.randrange(depth+1))
                for rank in range(length):
                    j = bucket + 64 * rank
                    # Even bucket 0 never uses the sentinel. Include SIZE_MAX.
                    keys[j] = M if bucket == 63 and rank == 0 else j + 64
                    values[j] = rng.choice(EDGES)
            yield keys, values


def table():
    rng = Random(89125)
    for keys, vals in layouts(rng):
        d = {"t.keys":keys, "t.values":vals, "t.cap":len(keys)}
        occupied = [x for x in keys if x]
        queries = EDGES + [len(keys)+65, len(keys)+127, rng.getrandbits(64)]
        if occupied:
            queries += [occupied[0], occupied[-1], rng.choice(occupied)]
        for k in sorted(set(queries)):
            for p in PERMITS:
                yield "table_put", dict(d, k=k, v=(M-k)), p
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
