"""Freeze one verified pair, generate four fresh trees, then run the checked judge."""
import csv
import secrets
import shutil
import statistics
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from screen import BLOOD, HERE, check, digest, oracle, sample, save, score
from stage import checked, read, select
from trees import SHAPES, SCREEN_SEED, generate, inspect


def table(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    result = {}
    for task in dict.fromkeys(r["workload"] for r in rows):
        group = [r for r in rows if r["workload"] == task]
        pairs = [(int(r["base_ns"]), int(r["candidate_ns"])) for r in group]
        ratios = [a / b for a, b in pairs]
        cpu = [int(r["base_cpu_us"]) / int(r["candidate_cpu_us"]) for r in group]
        result[task] = dict(before=statistics.median(a for a, _ in pairs),
                            after=statistics.median(b for _, b in pairs),
                            wall=statistics.median(ratios), cpu=statistics.median(cpu),
                            wins=sum(x > 1 for x in ratios))
    return result


def decision(runner, path):
    # The original C judge checks completeness, order, CPU and wall times
    # as well as the 53-win threshold before we apply the additional veto.
    base = score(runner, "holdout", path)
    rows = table(path)
    check(tuple(rows) == SHAPES, "unexpected holdout shape")
    reasons = []
    if base["decision"] != "PROMOTE":
        reasons.append("checked policy veto")
    for task, row in rows.items():
        if row["wall"] < 1 or row["after"] > row["before"]:
            reasons.append("regression on " + task)
    return dict(decision="KEEP" if reasons else "PROMOTE", reasons=reasons, policy=base, tasks=rows)


def freeze(out):
    info, name = select(out, out / "runner", True)
    trial = out / "trial"
    d = trial / "examples/blood"
    proof = read(trial / "checked.json")
    check(proof["name"] == name and proof["snapshot"] == checked(d, info, name)
          and proof["proof_log"] == digest(trial / "proof.log"), "stale verification")
    stress = read(d / "build/stress.json")
    check(stress["source"] == info["binaries"][name]["source"] and
          stress["binary"] == info["binaries"][name]["binary"] and
          stress["script"] == digest(HERE / "stress.py") and
          all(digest(BLOOD / f) == h for f, h in stress["tests"].items()), "stale stress check")
    return dict(screen=digest(out / "screen.json"), selected=name, runner=info["runner"],
                script=digest(Path(__file__)), proof=proof, stress=stress,
                binaries={k: info["binaries"][k]["binary"] for k in ("stock", name)})


def verify_pair(d, meta):
    check(digest(d / "runner") == meta["runner"] and all(
        digest(d / n) == sha for n, sha in meta["binaries"].items()), "changed executable")


def main(out):
    meta = freeze(out)
    name = meta["selected"]
    dest = out / "holdout"
    dest.mkdir()
    for n in ("runner", "stock"):
        shutil.copy2(out / n, dest / n)
    shutil.copy2(out / "trial/examples/blood/build/cgrep", dest / name)
    verify_pair(dest, meta)
    save(dest / "result.json", dict(decision="KEEP", incomplete=True))
    save(dest / "freeze.json", meta)
    frozen = digest(dest / "freeze.json")
    seeds = {t: 2**63 + secrets.randbits(63) for t in SHAPES}
    check(SCREEN_SEED not in seeds.values() and len(set(seeds.values())) == 4, "reused seed")
    save(dest / "seeds.json", seeds)
    d = dest / "corpus"
    d.mkdir()
    trees = {t: generate(t, seeds[t], d / t) for t in SHAPES}
    refs = oracle(dest, d, "holdout")
    data = dict(freeze=frozen, seeds=seeds, trees=trees, oracles=refs)
    save(dest / "inputs.json", data)
    print("Frozen pair and new input identities in", dest, flush=True)
    verify_pair(dest, meta)
    sample(dest, "holdout", name, d)
    verify_pair(dest, meta)
    check(meta == freeze(out) and frozen == digest(dest / "freeze.json") and
          data == read(dest / "inputs.json") and seeds == read(dest / "seeds.json"),
          "changed confirmation inputs")
    check(all(inspect(d / t) == trees[t] for t in SHAPES) and
          all(digest(d / "oracle" / p) == sha for p, sha in refs.items()), "changed data or output")
    result = decision(dest / "runner", dest / (name + ".csv"))
    save(dest / "result.json", result)
    print(result)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
