"""Rebuild the comparison from C sources, proof inputs and original timing rows."""
import argparse
import hashlib
import shutil
import sys
import tempfile
from pathlib import Path
from statistics import geometric_mean, median

sys.dont_write_bytecode = True
import race
from race import (BLOOD, BUILD, CANDIDATES, HERE, REPLAY, RESULTS, SHAPES, capacity,
                  check, decision, digest, generate, inspect, read, run, trial, widths)
from replay import ledger, oracle, rows
from trees import SCREEN_SEED

LOGS = {"verified/verified": "receipt.txt", "verified/source/inputs.sha256": "inputs.sha256",
        "verified/WorkQueue.log": "queue-audit.txt"}
for unit in ("Slots", "Claim"):
    for f in ("audit.log", "translation.log", "checked.c"):
        LOGS["verified/" + unit + "/" + f] = unit + "/" + f.replace(".log", ".txt")


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def reconstruct(info):
    prev = read(trial.ARCHIVE / "screen-freeze.json")
    check(all(info[k] == prev[k] for k in ("ledger", "receipt", "generated", "recipe", "flags",
          "runner", "compiler", "reference", "trees", "oracles", "target"))
          and info["binaries"]["stock"] == prev["binaries"]["stock"], "changed baseline")
    production = trial.WORKERS / "results/production.sha256"
    check(digest(production) == info["ledger"], "stale production ledger")
    files = ledger(production)
    files["WorkQueue.lean"] = digest(trial.WORKERS / "WorkQueue.lean")
    for d, names in ((trial.HERE, trial.MODEL), (HERE, race.CLAIM)):
        for f in names:
            files[f] = digest(d / f)
    for name in CANDIDATES:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copyfile(BLOOD / "tree.h", root / "tree.h")
            parts = race.recipe(root, name)
            files["tree.h"] = digest(root / "tree.h")
            expected = sha("".join(f"{files[p]}  {p}\n" for p in sorted(files)))
            meta = info["binaries"][name]
            check(meta["source"] == files["tree.h"] and meta["ledger"] == expected
                  and meta["project"] == sha(race.project(*parts, expected)), "different C or recipe")


def proof(out, info, name):
    f = read(out / "holdout/freeze.json")
    meta = info["binaries"][name]
    pair = {k: info["binaries"][k]["binary"] for k in ("stock", name)}
    check(f["selected"] == name and f["binaries"] == pair and f["runner"] == info["runner"]
          and f["screen"] == digest(out / "screen.json"), "changed finalist")
    d = out / "proof"
    p = f["proof"]
    snapshot = {k: digest(d / path) for k, path in LOGS.items()}
    snapshot.update({"cgrep": pair[name], "verified/Search/checked.c": info["generated"]})
    check(p["name"] == name and p["snapshot"] == snapshot and p["proof_seconds"] > 0
          and p["log"] == digest(d / "proof.txt") and digest(d / "run.clean") == meta["project"]
          and snapshot["verified/source/inputs.sha256"] == meta["ledger"], "stale proof")
    audit = read(d / "capacity.json")
    capacity.validate(audit)
    stress = read(d / "stress.json")
    check(stress == f["stress"] and audit == f["capacity"] and stress["binary"] == pair[name]
          and stress["source"] == meta["source"] == audit["source"] and stress["name"] == name
          and stress["script"] == digest(trial.HERE / "native.py")
          and (stress["remainder"], stress["regular"], stress["tsan"]) == (9, 24, 5), "stale tests")
    stats = stress["results"]
    check(stats["retire"]["early"] and stats["retire"]["late"] and stats["wait"]["observed"]
          and stats["wait"]["early"] == stats["wait"]["late"] == 0 and stats["wait"]["claimed"] == 6
          and stats["saturated"]["claimed"] == 65 and stats["saturated"]["full"], "missing stress cases")


def datasets(out, info, name, corpus=False):
    hold = out / "holdout"
    seeds = read(hold / "seeds.json")
    data = read(hold / "inputs.json")
    check(data["freeze"] == digest(hold / "freeze.json") and data["seeds"] == seeds
          and set(seeds) == set(SHAPES) and len(set(seeds.values())) == len(SHAPES)
          and all(2**61 <= s < 2**62 for s in seeds.values()), "wrong freeze or reused seed")
    samples = [r for n in CANDIDATES for r in rows(out / (n + ".csv"))]
    if corpus:
        check(inspect(BUILD / "corpus/compiler") == info["trees"]["compiler"], "different compiler corpus")
        for task, query in (("public", "pub fn"), ("rare", "VM_MAX_BYTES")):
            oracle(BUILD / "corpus", task, query, "compiler", info["oracles"], samples)
    for record, raw, cases in (
        (info, samples, {"flat": "pub fn", "skew": "pub fn"}),
        (data, rows(hold / (name + ".csv")),
         dict(zip(SHAPES, ("pub fn", "VM_MAX_BYTES", "Lineage", "pub struct ")))),
    ):
        for shape, query in cases.items():
            with tempfile.TemporaryDirectory() as tmp:
                target = Path(tmp) / shape if corpus else None
                seed = record.get("seeds", {}).get(shape, SCREEN_SEED)
                check(generate(shape, seed, target) == record["trees"][shape], "different corpus")
                if corpus:
                    oracle(Path(tmp), shape, query, shape, record["oracles"], raw)


def review(out, corpus=False):
    info, name = race.select(out, False)
    reconstruct(info)
    proof(out, info, name)
    datasets(out, info, name, corpus)
    path = out / "holdout" / (name + ".csv")
    result = decision(REPLAY, path)
    check(result == read(out / "holdout/result.json"), "decision disagrees with samples")
    return info, name, result


def gap(out, selected):
    # Same runner and four public tasks. No confirmation data. Use
    # absolute times here, distinct from ratios used in the paired vote.
    def elapsed(table, field):
        cases = ("public", "rare", "flat", "skew")
        return geometric_mean(median(int(r[field]) for r in table if r["workload"] == task)
                              for task in cases) / 1e6

    times = {}
    baseline = []
    for name in (*CANDIDATES, *widths.ORDER):
        path = out if name in CANDIDATES else out / "widths"
        table = rows(path / (name + ".csv"))
        times[name] = elapsed(table, "candidate_ns")
        baseline.append(elapsed(table, "base_ns"))
    # Production is the only verified control. Use its fastest measured
    # duration across identical screens for both denominators.
    times["stock"] = min(baseline)
    verified = min(times["stock"], times[selected])
    eligible = min(times[n] for n in (*CANDIDATES, "stock"))
    fastest = min(times, key=times.get)
    return times, fastest, verified / eligible - 1, verified / times[fastest] - 1


def replay(corpus):
    import probe
    import profile_io
    info, name, decision = review(RESULTS, corpus)
    for control in ("probes", "host"):
        print("Directory opens", control)
        probe.report(RESULTS / control)
    check(read(RESULTS / "probes/probe.json")["binary"] == read(RESULTS / "host/probe.json")["binary"],
          "probe executables differ")
    widths.replay(RESULTS / "widths")
    times, fastest, eligible, all_tests = gap(RESULTS, name)
    print(f"Public geometric means (ms): {name} {times[name]:.4f}, {fastest} {times[fastest]:.4f}")
    print(f"Verification gap: eligible {eligible:.2%}, including exploratory controls {all_tests:.2%}")
    profile_io.report(RESULTS / "profile", info, name)
    print("Selected", name, flush=True)
    with (RESULTS / "holdout" / (name + ".csv")).open() as f:
        run(BUILD, REPLAY, "report", "queue", "holdout", stdin=f)
    print("Final decision", decision["decision"], *decision["reasons"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", action="store_true", help="regenerate all eight sorted rg outputs")
    replay(parser.parse_args().corpus)
