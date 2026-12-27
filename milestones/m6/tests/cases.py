"""Deterministic boundary and duplicate-heavy calls. Run with python3 -B -m tests.cases."""
import json
from pathlib import Path
from random import Random
from .differential import compare

M = 2**64-1
WORDS = [0, 1, 2, 3, 7, 2**32-1, 2**32, 2**63-1, 2**63, M-1, M]
ROOT = Path(__file__).resolve().parents[1]


def cursor():
    caps = set(WORDS[1:] + [4096, 4294967311])
    for cap in sorted(caps):
        for pos in sorted({0, cap//2, cap-1}):
            yield "advance", dict(pos=pos, cap=cap)
    rng = Random(127)
    for _ in range(512):
        cap = rng.randint(1, M)
        yield "advance", dict(pos=rng.randrange(cap), cap=cap)


def search():
    rng = Random(1021)
    for n in [*range(17), 31, 32, 33, 63, 64, 127, 128]:
        for extra in ([], [M, 0]):  # the unused tail need not be sorted
            for keys in ([7]*n, sorted(rng.choices(WORDS,k=n)), sorted(rng.getrandbits(64) for _ in range(n))):
                probes = sorted(set(WORDS + ([keys[0],keys[n//2],keys[-1]] if keys else [])))
                for x in probes:
                    yield "lower_bound", dict(keys=keys+extra, n=n, x=x)


def fill():
    rng = Random(92)
    for size in list(range(17)) + [31, 32, 33, 65]:
        buf = [rng.getrandbits(64) for _ in range(size)]
        for n in range(size+1):
            for x in (0, 7, M):
                yield "fill", dict(dst=buf, n=n, x=x)


def bag():
    rng = Random(607)
    for cap in [*range(13), 31, 64]:
        for length in range(cap+1):
            for extra in (0, 2):
                data = [rng.choice([0, M, 7, 7, rng.getrandbits(64)]) for _ in range(cap+extra)]
                state = {"b.data":data, "b.cap":cap, "b.len":length}
                yield "bag_clear", state
                yield "bag_insert", dict(state, x=rng.choice(WORDS))
                for i in sorted({0, length//2, max(0, length-1), length, M}):
                    yield "bag_erase", dict(state, i=i)
                    yield "bag_peek", dict(state, i=i, out=[M-1]* (1+extra))


def dual():
    rng = Random(707)
    for cap in range(12):
        for left in range(cap+1):
            for right in range(cap-left+1):
                for extra in (0, 3):
                    data = [rng.getrandbits(64) for _ in range(cap+extra)]
                    state = {"s.data":data, "s.cap":cap, "s.left":left, "s.right":right}
                    for side in ("left", "right"):
                        yield "push_"+side, dict(state, x=rng.choice(WORDS))
                        yield "pop_"+side, dict(state, out=[M]*(1+extra))


def main():
    cases = {"fill": list(fill()), "min": [("smaller", dict(a=a,b=b)) for a in WORDS for b in WORDS],
             "bag": list(bag()), "dual": list(dual()), "advance_mod": list(cursor()),
             "advance_if": list(cursor()), "linear": list(search()), "binary": list(search()), "hybrid": list(search()), "tuned": list(search())}
    reports = {}
    for name, examples in cases.items():
        project = ROOT/("fixtures" if name in ("fill","min") else "projects")/name
        evidence = ROOT/"evidence"/name
        r = compare(project, examples, evidence/"unit.o")
        sha = r["sha256"]
        if sha["ir"] != sha["lean"] or not sha["ir_visible"] == sha["O0"] == sha["O3"]:
            raise ValueError("digest mismatch")
        if sha["O3_object"] != json.loads((evidence/"receipt.json").read_text())["artifacts"]["unit.o"]:
            raise ValueError("tested object is not the object on the receipt")
        reports[name] = r
    for key in ("cases", "ir_visible", "O3"):
        if reports["advance_mod"]["sha256"][key] != reports["advance_if"]["sha256"][key]:
            raise ValueError("cursor disagreement")
        if len({reports[a]["sha256"][key] for a in ("linear","binary","hybrid","tuned")}) != 1:
            raise ValueError("search disagreement")
    print(json.dumps(reports, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
