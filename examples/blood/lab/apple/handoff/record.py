"""Save replayable records or audit an existing experiment without running a timer."""
import argparse
import hashlib
import re
import shutil
import sys
import tempfile
from pathlib import Path
from statistics import geometric_mean, median

sys.dont_write_bytecode = True
import contest
from recipes import (ARMS, BLOOD, BUILD, LEGACY, OPEN, PREV, RESULTS, check,
                     digest, header, race, read, trial)
from replay import ledger, oracle, rows


def logs(name):
    mapping = {"verified/verified": "receipt.txt", "verified/source/inputs.sha256": "inputs.sha256",
               "verified/WorkQueue.log": "queue-audit.txt"}
    if name in OPEN:
        mapping["verified/Ownership.log"] = "ownership-audit.txt"
    for unit in contest.units(name):
        for f in ("checked.c", "audit.log", "translation.log"):
            mapping["verified/" + unit + "/" + f] = unit + "/" + f.replace(".log", ".txt")
    return mapping


def export(job, dest):
    # Keep the raw records, not a regenerated decision.
    hold = job / "holdout"
    f = read(hold / "freeze.json")
    name = f["selected"]
    check(contest.freeze(job) == f and read(hold / "result.json") ==
          race.decision(hold / "runner", hold / (name + ".csv")), "incomplete job")
    race.verify_pair(hold, f)
    dest.mkdir(parents=True)
    for path in ("screen-freeze.json", "screen.json", "matched.csv"):
        shutil.copyfile(job / path, dest / path)
    (dest / "holdout").mkdir()
    for path in ("freeze.json", "seeds.json", "inputs.json", "result.json", name + ".csv"):
        shutil.copyfile(hold / path, dest / "holdout" / path)
    for n in ARMS[1:]:
        root = job / "proofs" / n
        dst = dest / "proofs" / n
        dst.mkdir(parents=True)
        for path, filename in logs(n).items():
            (dst / filename).parent.mkdir(exist_ok=True)
            shutil.copyfile(root / "build" / path, dst / filename)
        for key in f["tests"][n]:
            shutil.copyfile(root / (key + ".json"), dst / (key + ".json"))
        shutil.copyfile(root / "proof.txt", dst / "proof.txt")
        shutil.copyfile(root / "src/run.clean", dst / "run.clean")
        if n in LEGACY:
            shutil.copyfile(root / "src/legacy.c", dst / "legacy.c")


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def reconstruct(out, info):
    # The portable replay needs only the existing production ledger and
    # the actual files patched or added by the experiment.
    production = trial.WORKERS / "results/production.sha256"
    check(digest(production) == info["ledger"], "different production snapshot")
    for name in ARMS:
        files = ledger(production)
        meta = info["binaries"][name]
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            shutil.copyfile(BLOOD / "tree.h", d / "tree.h")
            header(d, name)
            files.update(ledger(d / "inputs.sha256"))
            encoded = "".join(f"{files[k]}  {k}\n" for k in sorted(files))
            body = (d / "run.clean").read_text().split("\n", 1)[1]
            project = f"manifest {sha(encoded)} inputs.sha256\n" + body
            check(meta["ledger"] == sha(encoded) and meta["source"] == files["tree.h"]
                  and meta["project"] == sha(project), "changed recipe for " + name)
            if name in LEGACY:
                check(digest(out / "proofs" / name / "legacy.c") == files["legacy.c"],
                      "different legacy translation")


def proofs(out, info, name):
    f = read(out / "holdout/freeze.json")
    tests = {}
    bins = info["binaries"]
    for n in ARMS[1:]:
        root = out / "proofs" / n
        tests[n] = contest.qualification(root, info, n)
        p = read(root / "proof.json")
        snap = {k: digest(root / path) for k, path in logs(n).items()}
        snap.update({"cgrep": bins[n]["binary"], "verified/Search/checked.c": info["generated"]})
        check(p["log"] == digest(root / "proof.txt") and p["proof_seconds"] > 0
              and p["name"] == n and p["snapshot"] == snap
              and snap["verified/source/inputs.sha256"] == bins[n]["ledger"]
              and digest(root / "run.clean") == bins[n]["project"], "stale proof for " + n)
    check(f == dict(selected=name, screen=digest(out / "screen.json"), runner=info["runner"],
                    tests=tests, binaries={"stock": bins["m4"]["binary"], name: bins[name]["binary"]}),
          "changed frozen pair")


def datasets(out, info, name, corpus):
    d = out / "holdout"
    seeds = read(d / "seeds.json")
    data = read(d / "inputs.json")
    check(data["freeze"] == digest(d / "freeze.json") and data["seeds"] == seeds
          and set(seeds) == set(race.SHAPES) and len(set(seeds.values())) == len(seeds)
          and all(2**60 <= s < 2**61 for s in seeds.values()), "wrong freeze or reused seed")
    screen = rows(out / "matched.csv")
    samples = rows(d / (name + ".csv"))
    if corpus:
        check(race.inspect(BUILD / "corpus/compiler") == info["trees"]["compiler"],
              "different public compiler tree")
        for task, query in (("public", "pub fn"), ("rare", "VM_MAX_BYTES")):
            oracle(BUILD / "corpus", task, query, "compiler", info["oracles"], screen)
    for record, raw, cases in (
        (info, screen, {"flat": "pub fn", "skew": "pub fn"}),
        (data, samples, dict(zip(race.SHAPES, ("pub fn", "VM_MAX_BYTES", "Lineage", "pub struct ")))),
    ):
        for shape, query in cases.items():
            with tempfile.TemporaryDirectory() as tmp:
                target = Path(tmp) / shape if corpus else None
                seed = record.get("seeds", {}).get(shape, trial.SCREEN_SEED)
                check(race.generate(shape, seed, target) == record["trees"][shape], "different corpus")
                if corpus:
                    oracle(Path(tmp), shape, query, shape, record["oracles"], raw)


def review(out, corpus=False):
    check(digest(PREV / "results/manifest.sha256") == (PREV / "approved.sha256").read_text().strip(),
          "different incumbent archive")
    race.run(PREV / "results", "sha256sum", "--quiet", "--strict", "-c", "manifest.sha256")
    info, name = contest.select(out, False)
    reconstruct(out, info)
    proofs(out, info, name)
    datasets(out, info, name, corpus)
    d = out / "holdout"
    result = race.decision(race.REPLAY, d / (name + ".csv"))
    check(result == read(d / "result.json"), "different promotion decision")
    return name, result


def preflight(path):
    lines = path.read_text().splitlines()
    for phase in ("Matched", "Confirmation", "M4", "Profile", "Port"):
        for attempt in range(1, 5):
            check(len(lines) >= 4 and lines.pop(0) == f"{phase} preflight {attempt}",
                  "missing CPU samples for " + phase)
            values = []
            for _ in range(3):
                m = re.fullmatch(r"CPU usage: [0-9.]+% user, [0-9.]+% sys, ([0-9.]+)% idle", lines.pop(0))
                check(m and 0 <= float(m[1]) <= 100, "invalid CPU sample")
                values.append(float(m[1]))
            if min(values[1:]) >= 85:
                break
        else:
            raise ValueError("insufficient idle time for " + phase)
    check(not lines, "extra CPU samples")


def contrasts(out):
    # The ranking reader has already checked round, arm and position.
    # Compare inside each round. A ratio of two reported medians would
    # lose the pairing, especially for the arms run without M4 as baseline.
    samples = {(r["workload"], int(r["round"]), ARMS[int(r["arm"])]):
               (int(r["wall_ns"]), int(r["cpu_us"])) for r in rows(out / "matched.csv")}
    for before, after in (("batch4", "direct4"), ("burst", "m4"),
                          ("batch4", "burst"), ("direct4", "m4")):
        groups = [[(samples[t, r, before], samples[t, r, after]) for r in range(24)]
                  for t in contest.TASKS]
        wall, cpu = [geometric_mean(median(a[k] / b[k] for a, b in pairs)
                                    for pairs in groups) for k in (0, 1)]
        wins = sum(a[0] > b[0] for pairs in groups for a, b in pairs)
        print(f"{before} to {after}  {wall:.4f}x wall  {cpu:.4f}x CPU  {wins}/96 wins")


def report(out, corpus):
    winner, result = review(out, corpus)
    scores = read(out / "screen.json")["scores"]
    elapsed = {k: s["ns"] for k, s in scores.items()}
    verified = {"m4"}
    print("Arm       Wall ms   M4/arm     CPU   Proof s")
    for name in ARMS:
        rec = scores[name]
        seconds = "prior"
        if name != "m4":
            p = read(out / "proofs" / name / "proof.json")
            verified.add(p["name"])
            seconds = f"{p['proof_seconds']:.2f}"
        print(f"{name:8s} {rec['ns']/1e6:8.4f} {rec['wall']:8.4f} {rec['cpu']:7.4f} {seconds:>9}")
    gap = min(elapsed[n] for n in verified) / min(elapsed.values()) - 1
    print(f"Matched project verification gap {gap:.3%}. Selected {winner}.")
    contrasts(out)
    print(result)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--corpus", action="store_true")
    p.add_argument("--export", type=Path)
    p.add_argument("--dest", type=Path, help="new directory for an export, or the archive to replay")
    args = p.parse_args()
    if args.export:
        if not args.dest or args.dest.exists():
            p.error("--export requires an unused --dest directory")
        export(args.export.resolve(), args.dest)
    else:
        args.dest = args.dest or RESULTS
        if args.dest.resolve() == RESULTS or (args.dest / "load.txt").exists():
            preflight(args.dest / "load.txt")
        else:
            print("Custom export has no CPU preflight record.")
    report(args.dest, args.corpus)
