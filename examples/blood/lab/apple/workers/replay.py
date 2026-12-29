"""Recompute the Apple worker vote without timing anything or installing a CLI."""
import argparse
import csv
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from statistics import median

sys.dont_write_bytecode = True
from confirm import decision
from screen import BLOOD, BUILD, HERE, NAMES, PRIOR, check, digest, proposal, run
from stage import ARCHIVE, model, read, select
from trees import SHAPES, SCREEN_SEED, generate, inspect

RUNNER = BUILD / "tune-replay"


def ledger(path):
    lines = path.read_text().splitlines()
    files = {line[66:]: line[:64] for line in lines if line[64:66] == "  "}
    check(len(files) == len(lines), "malformed or duplicate input")
    return files


def artifacts(root, info, name, freeze):
    pair = {k: info["binaries"][k]["binary"] for k in ("stock", name)}
    check(freeze["selected"] == name and freeze["binaries"] == pair and
          freeze["runner"] == info["runner"] and freeze["script"] == digest(HERE / "confirm.py")
          and freeze["screen"] == digest(root / "screen.json"), "changed finalist or protocol")
    prior = read(PRIOR)
    check(digest(root / "production.sha256") == info["ledger"] == prior["ledgers"]["after"]
          and info["receipt"] == prior["receipts"]["after"] == digest(root / "production-receipt.txt")
          and pair["stock"] == prior["binaries"]["after"], "wrong Apple production baseline")
    files = ledger(root / "production.sha256")
    check(files["tree.h"] == info["binaries"]["stock"]["source"] == digest(BLOOD / "tree.h"),
          "wrong production tree")
    with tempfile.TemporaryDirectory() as d:
        for trial in NAMES:
            target = Path(d) / "tree.h"
            shutil.copyfile(BLOOD / "tree.h", target)
            proposal(Path(d), trial)
            check(digest(target) == info["binaries"][trial]["source"], "wrong patch " + trial)
    files["tree.h"] = info["binaries"][name]["source"]
    files["WorkQueue.lean"] = model()["WorkQueue.lean"]
    check(files == ledger(root / "candidate.sha256"), "unexpected source change")
    # Replay the private recipe. A fresh build has a different absolute
    # CLean launcher path, so compare its archived identity to the freeze.
    checkout = ledger(root / "checkout.sha256")
    recipe = (BLOOD / "project.clean").read_bytes() + b"\n" + (HERE / "model.clean").read_bytes()
    check(checkout.pop("../../build/clean") == info["verifier"]
          and checkout.pop("project.clean") == hashlib.sha256(recipe).hexdigest()
          and checkout.pop("tree.h") == files["tree.h"] and
          checkout.pop("WorkQueue.lean") == files["WorkQueue.lean"], "changed project recipe")
    for source, expected in checkout.items():
        check(digest(BLOOD / source) == expected, "stale proof input " + source)
    proof = freeze["proof"]
    snap = proof["snapshot"]
    check(proof["name"] == name and proof["proof_seconds"] > 0 and
          snap["source"] == digest(root / "candidate.sha256") and snap["binary"] == pair[name]
          and snap["receipt"] == digest(root / "receipt.txt") and snap["model"] == model()
          and snap["audit"] == digest(root / "queue-audit.txt"), "stale proof")
    stress = freeze["stress"]
    check(stress["binary"] == pair[name] and stress["source"] == files["tree.h"] and
          stress["script"] == digest(HERE / "stress.py") and
          stress["tests"] == {p: digest(BLOOD / p) for p in ("test-tree.sh", "test-grep.sh")},
          "stale stress check")
    r = stress["results"]
    check(r["retire"]["early"] > 0 and r["retire"]["late"] > 0 and r["wait"]["observed"] > 0
          and r["wait"]["early"] == r["wait"]["late"] == 0 and r["saturated"]["full"] > 0
          and r["saturated"]["claimed"] > 64, "missing retirement or saturation evidence")
    phases = read(root / "phase-builds.json")
    pilot = read(root / "pilot.json")
    check(pilot["profile"] == digest(HERE.parent / "profile.py")
          and pilot["timer"] == phases["timer"], "wrong pilot instrumentation")
    check(phases["stock"]["source"] == info["binaries"]["stock"]["source"]
          and phases["trial"]["source"] == files["tree.h"] and
          phases["timer"] == digest(HERE.parent / "scheduler.h")
          and phases["script"] == digest(HERE / "phases.py"), "wrong phase instrumentation")


def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def reference(base, pattern, directory):
    env = dict(os.environ, LC_ALL="C")
    env.pop("RIPGREP_CONFIG_PATH", None)
    output = subprocess.check_output(["rg", "-n", pattern, directory], cwd=base, env=env, timeout=60)
    return output.split(b"\n")


def oracle(base, task, pattern, directory, hashes, samples):
    lines = reference(base, pattern, directory)
    check(lines.pop() == b"", "missing final LF")
    output = b"".join(line + b"\n" for line in sorted(lines))
    check(hashlib.sha256(output).hexdigest() == hashes[task + ".stdout"] and
          {int(r["stdout_bytes"]) for r in samples if r["workload"] == task} == {len(output)},
          "reference output differs for " + task)


def datasets(root, info, corpus):
    hold = root / "holdout"
    data = read(hold / "inputs.json")
    seeds = read(hold / "seeds.json")
    check(data["freeze"] == digest(hold / "freeze.json") and data["seeds"] == seeds
          and set(seeds) == set(SHAPES) and len(set(seeds.values())) == len(SHAPES)
          and all(2**63 <= s < 2**64 and s != SCREEN_SEED for s in seeds.values()),
          "changed freeze or reused seed")
    screen = [row for n in NAMES for row in rows(root / (n + ".csv"))]
    votes = rows(hold / (read(root / "screen.json")["selected"] + ".csv"))
    if corpus:
        check(inspect(BUILD / "corpus/compiler") == info["trees"]["compiler"], "compiler changed")
        pilot = read(root / "pilot.json")
        lines = reference(BUILD, "pub fn", "corpus/compiler")
        check(len(lines) == pilot["rows"] + 1 and
              hashlib.sha256(b"\n".join(sorted(lines))).hexdigest() == pilot["sorted_output_sha256"],
              "wrong pilot output")
        for task, query in (("public", "pub fn"), ("rare", "VM_MAX_BYTES")):
            oracle(BUILD / "corpus", task, query, "compiler", info["oracles"], screen)
    for phase, queries, samples in (
        (info, {"flat": "pub fn", "skew": "pub fn"}, screen),
        (data, dict(zip(SHAPES, ("pub fn", "VM_MAX_BYTES", "Lineage", "pub struct "))), votes),
    ):
        for shape, query in queries.items():
            seed = phase.get("seeds", {}).get(shape, SCREEN_SEED)
            with tempfile.TemporaryDirectory() as tmp:
                tree = Path(tmp) / shape if corpus else None
                check(generate(shape, seed, tree) == phase["trees"][shape], "tree differs " + shape)
                if corpus:
                    oracle(Path(tmp), shape, query, shape, phase["oracles"], samples)


def diagnostics(root, files):
    pilot = rows(root / "profile.csv")
    phases = rows(root / "phases.csv")
    check(len(pilot) == 6 * (14 + 4) and len(phases) == 3 * 6, "incomplete profile")

    def group(data, name, n):
        chosen = [r for r in data if r["case"] == name]
        check([int(r["round"]) for r in chosen] == list(range(n)) and
              all(int(r["workers"]) == (1 if name == "single" else 6) for r in chosen),
              "wrong profile runs for " + name)
        return chosen

    def ms(data, field):
        return median(int(r[field + "_ns"]) for r in data) / 1e6

    print("Pilot medians (ms), early retirements and subsequent publications")
    for name in ("single", "stock", "retire", "wait", "links", "both"):
        timed = group([r for r in pilot if r["profile"] == "0"], name, 14)
        detailed = group([r for r in pilot if r["profile"] == "1"], name, 4)
        early, late = [sum(int(r[k]) for r in timed + detailed) for k in ("early", "late")]
        check(name in ("retire", "links") or early == late == 0, "early worker retirement")
        print(f"{name:9} {ms(timed, 'wall'):8.3f} {early:3} {late:3}")
    print("Worker sums (ms)   enum      I/O     scan   format    queue     wait  retired")
    for name in ("single", "stock", "trial"):
        data = group(phases, name, 6)
        check(all(int(r["relative"]) + int(r["full"]) == files for r in data), "wrong file count")
        times = [ms(data, k) for k in ("enum", "io", "scan", "format", "queue", "wait", "retired")]
        print(f"{name:14}" + "".join(f"{v:9.3f}" for v in times))


def replay(root, corpus=False):
    info, winner = select(root, RUNNER, False)
    hold = root / "holdout"
    artifacts(root, info, winner, read(hold / "freeze.json"))
    datasets(root, info, corpus)
    path = hold / (winner + ".csv")
    result = decision(RUNNER, path)
    check(result == read(hold / "result.json"), "wrong confirmation result")
    diagnostics(root, info["trees"]["compiler"]["files"])
    print("Selected", winner, flush=True)
    with path.open() as f:
        run(BUILD, RUNNER, "report", "queue", "holdout", stdin=f)
    print("Final decision", result["decision"], *result["reasons"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", action="store_true", help="also rebuild all rg reference outputs")
    replay(ARCHIVE, parser.parse_args().corpus)
