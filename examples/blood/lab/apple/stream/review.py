"""Replay the streaming experiment against the recorded production snapshot."""
import argparse
import hashlib
import shutil
import sys
import tempfile
from pathlib import Path
from statistics import median

sys.dont_write_bytecode = True
from trial import (ARCHIVE, BLOOD, BUILD, CANDIDATES, CONTROL, HERE, NAMES, REPLAY,
                   SCREEN_SEED, SHAPES, WORKERS, check, decision, digest, generate, inspect,
                   prepare, read, run, select)
from phases_cpu import MODES, ROUNDS
import calls
import pilot
from replay import ledger, oracle, rows


def sha(data):
    return hashlib.sha256(data.encode()).hexdigest()


def reconstruct(out, info):
    prior = WORKERS / "results"
    check(info["ledger"] == digest(prior / "production.sha256")
          and info["receipt"] == digest(prior / "production-receipt.txt")
          and info["generated"] == read(prior / "holdout/freeze.json")["proof"]["snapshot"]["generated"],
          "wrong production inputs")
    prev = read(prior / "screen-freeze.json")["binaries"]
    check(all(info["binaries"][k] == prev[k] for k in ("stock", CONTROL)), "wrong control")
    files = ledger(prior / "production.sha256")
    files["WorkQueue.lean"] = digest(WORKERS / "WorkQueue.lean")
    for f in ("slots.c", "Slots.lean"):
        files[f] = digest(HERE / f)
    for name in CANDIDATES:
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp)
            shutil.copyfile(BLOOD / "tree.h", src / "tree.h")
            fragment = prepare(src, name)
            files["tree.h"] = fragment["source"]
            expected = sha("".join(f"{files[p]}  {p}\n" for p in sorted(files)))
            recipe = (src / "run.clean").read_text().replace(fragment["ledger"], expected, 1)
            meta = info["binaries"][name]
            check(meta["source"] == files["tree.h"] and meta["ledger"] == expected
                  and meta["project"] == sha(recipe), "different C or recipe " + name)


def proof(out, info, name, frozen):
    d = out / "proof"
    pair = {n: info["binaries"][n]["binary"] for n in ("stock", name)}
    check(frozen["selected"] == name and frozen["binaries"] == pair and
          frozen["runner"] == info["runner"] and frozen["screen"] == digest(out / "screen.json"),
          "changed finalist")
    record = frozen["proof"]
    snapshot = record["snapshot"]
    logs = {"verified/Slots/checked.c": "checked.c", "verified/Slots/audit.log": "slots-audit.txt",
            "verified/Slots/translation.log": "translation.txt", "verified/verified": "receipt.txt",
            "verified/WorkQueue.log": "queue-audit.txt", "verified/source/inputs.sha256": "inputs.sha256"}
    check(record["name"] == name and record["proof_seconds"] > 0 and
          record["log"] == digest(d / "proof.txt") and snapshot["cgrep"] == pair[name]
          and snapshot["verified/Search/checked.c"] == info["generated"]
          and all(snapshot[p] == digest(d / f) for p, f in logs.items())
          and digest(d / "inputs.sha256") == info["binaries"][name]["ledger"]
          and digest(d / "run.clean") == info["binaries"][name]["project"], "stale proof")
    stress = read(d / "stress.json")
    check(stress == frozen["stress"] and stress["script"] == digest(HERE / "native.py")
          and stress["binary"] == pair[name] and stress["source"] == info["binaries"][name]["source"]
          and stress["regular"] == 24 and stress["tsan"] == 5 and stress["remainder"] == 9,
          "stale tests")
    r = stress["results"]
    check(r["retire"]["late"] and r["retire"]["early"] and r["wait"]["observed"]
          and r["wait"]["early"] == r["wait"]["late"] == 0 and r["wait"]["claimed"] == 6
          and r["saturated"]["claimed"] == 65 and r["saturated"]["full"] > 0, "bad stress results")


def datasets(out, info, name, corpus):
    hold = out / "holdout"
    seeds = read(hold / "seeds.json")
    data = read(hold / "inputs.json")
    check(data["freeze"] == digest(hold / "freeze.json") and data["seeds"] == seeds
          and set(seeds) == set(SHAPES) and len(set(seeds.values())) == 4
          and all(2**62 <= x < 2**63 for x in seeds.values()), "changed freeze or seed reuse")
    screen = [r for n in NAMES for r in rows(out / (n + ".csv"))]
    votes = rows(hold / (name + ".csv"))
    if corpus:
        check(inspect(BUILD / "corpus/compiler") == info["trees"]["compiler"], "changed compiler tree")
        for task, query in (("public", "pub fn"), ("rare", "VM_MAX_BYTES")):
            oracle(BUILD / "corpus", task, query, "compiler", info["oracles"], screen)
    for meta, samples, queries in (
        (info, screen, {"flat": "pub fn", "skew": "pub fn"}),
        (data, votes, dict(zip(SHAPES, ("pub fn", "VM_MAX_BYTES", "Lineage", "pub struct ")))),
    ):
        for shape, query in queries.items():
            with tempfile.TemporaryDirectory() as tmp:
                target = Path(tmp) / shape if corpus else None
                seed = meta.get("seeds", {}).get(shape, SCREEN_SEED)
                check(generate(shape, seed, target) == meta["trees"][shape], "changed input " + shape)
                if corpus:
                    oracle(Path(tmp), shape, query, shape, meta["oracles"], samples)


def diagnostics(out, info, name):
    data = rows(out / "phases.csv")
    meta = read(out / "builds.json")
    check(len(data) == ROUNDS * len(MODES) * 2 and meta["script"] == digest(HERE / "phases_cpu.py")
          and meta["timer"] == digest(WORKERS.parent / "scheduler.h") and
          meta["oracle"] == read(WORKERS / "results/pilot.json")["sorted_output_sha256"],
          "changed phase tests")
    print("Clock    Walker      enum      I/O     scan   format    queue     wait   retire")
    for clock in ("wall", "cpu"):
        for case in MODES:
            which = "stock" if case == "single" else case
            candidate = name if which == "trial" else which
            check(meta[which]["source"] == info["binaries"][candidate]["source"], "wrong profile build")
            group = [r for r in data if r["clock"] == clock and r["case"] == case]
            check([int(r["round"]) for r in group] == list(range(ROUNDS))
                  and all(int(r["relative"]) + int(r["full"]) == 2388 and
                          int(r["workers"]) == (1 if case == "single" else 6)
                          and (clock == "wall" or not int(r["retired_ns"])) for r in group),
                  "wrong profile runs")
            fields = ["enum", "io", "scan", "format", "queue", "wait", "retired"]
            times = [median(int(r[k + "_ns"]) for r in group)/1e6 for k in fields]
            print(f"{clock:8} {case:7}" + "".join(f"{v:9.3f}" for v in times))


def review(out, corpus=False):
    info, name = select(out, False)
    reconstruct(out, info)
    hold = out / "holdout"
    proof(out, info, name, read(hold / "freeze.json"))
    datasets(out, info, name, corpus)
    path = hold / (name + ".csv")
    result = decision(REPLAY, path)
    check(result == read(hold / "result.json"), "different decision")
    pilot.replay(out)
    diagnostics(out, info, name)
    calls.report(out, info, name)
    print("Selected", name, flush=True)
    with path.open() as f:
        run(BUILD, REPLAY, "report", "queue", "holdout", stdin=f)
    print("Final decision", result["decision"], *result["reasons"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", action="store_true", help="also recompute every sorted rg oracle")
    review(ARCHIVE, parser.parse_args().corpus)
