#!/usr/bin/env python3
"""Local source experiments. Only run reviewed C and Lean in a trusted checkout."""
import argparse
import hashlib
import json
import math
import os
import platform
import random
import secrets
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASE = "incumbent"
FLAGS = ["-std=c17", "-O3", "-Wall", "-Wextra", "-Werror", "-fno-lto"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def files(directory):
    return {str(p.relative_to(directory)): digest(p)
            for p in sorted(directory.rglob("*")) if p.is_file()}


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def score(rows, candidates, tasks, rounds):
    """One median duration per equally repeated job, summed across the suite."""
    check(tasks and rounds > 0 and len(tasks) == len(set(tasks)), "invalid workload")
    check(candidates and len(set(candidates)) == len(candidates), "invalid candidate set")
    check(len({r["seed"] for r in rows}) == len(rows), "duplicate seeds")
    times = {c: {} for c in candidates}
    check(len(rows) == rounds * len(tasks), "incomplete timing set")
    for task in tasks:
        part = [r for r in rows if r["task"] == task]
        check(len(part) == rounds, "missing task")
        for row in part:
            check(sorted(row["ns"]) == sorted(candidates) == sorted(row["order"]),
                  "wrong candidates")
            check(all(type(ns) is int and ns > 0 for ns in row["ns"].values()),
                  "bad duration")
        for start in range(0, rounds, len(candidates)):
            cycle = part[start:start+len(candidates)]
            for position in range(len(candidates)):
                check(len({r["order"][position] for r in cycle}) == len(cycle),
                      "unbalanced timing order")
        for c in candidates:
            times[c][task] = statistics.median(r["ns"][c] for r in part)
    return times


def select(run):
    policy, attempts = run["policy"], run["attempts"]
    check(set(run["order"]) == set(attempts), "missing attempt")
    pool = [c for c in run["order"] if attempts[c].get("tested")]
    times = score(run["screen"], pool, policy["tasks"], policy["screen"])
    cost = {c: sum(t.values()) for c, t in times.items()}
    proved = [c for c in pool if attempts[c].get("verified")]
    out = {"decision": "KEEP", "screen_ns": times, "gap": None, "challenger": None}
    if proved:
        out["gap"] = min(cost[c] for c in proved) / min(cost.values()) - 1
    if BASE not in proved:
        return dict(out, reason="incumbent not verified")
    eligible = [c for c in proved if c != BASE]
    if not eligible:
        return dict(out, reason="no verified challenger")
    return dict(out, challenger=min(eligible, key=cost.get))


def decide(run):
    out = select(run)
    c = out["challenger"]
    if not c:
        check(not run["confirmation"] and "frozen" not in run, "unexpected holdout")
        return out
    policy = run["policy"]
    rows = run["confirmation"]
    check(run["frozen"] == {k: run["attempts"][k]["artifact"] for k in [BASE, c]},
          "different finalist or binary")
    train = {r["seed"] for r in run["screen"]}
    check(not train.intersection(r["seed"] for r in rows), "holdout reused")
    times = score(rows, [BASE, c], policy["tasks"], policy["pairs"])
    wins = sum(r["ns"][BASE] > r["ns"][c] for r in rows)
    ratios = {t: times[BASE][t] / times[c][t] for t in policy["tasks"]}
    speed = sum(times[BASE].values()) / sum(times[c].values())
    reason = "inconclusive"
    if min(ratios.values()) < 1:
        reason = "workload regression"
    elif speed >= policy["min_speedup"] and wins >= policy["min_wins"] * len(rows):
        out["decision"] = "PROMOTE"
        reason = "all thresholds passed"
    return dict(out, reason=reason, paired_wins=wins, confirmation_ns=times,
                speedup=speed, ratios=ratios)


def validate(run, directory, candidate):
    a = run["attempts"][candidate]
    d = directory / candidate
    check(files(d / "input") == a["inputs"], f"changed source for {candidate}")
    if "artifact" in a:
        check(digest(d / "test") == a["artifact"], f"changed binary for {candidate}")
    if "test_log" in a:
        check(digest(d / "test.log") == a["test_log"], "changed test log")
    if a.get("proof_log"):
        check(digest(d / "proof.log") == a["proof_log"], "changed proof log")
    if a.get("verified"):
        check(a["tested"] and "artifact" in a and "proof_log" in a and
              files(d / "proof/source") == a["snapshot"] ==
              {n: h for n, h in a["inputs"].items() if n != "run.clean"} and
              digest(d / "proof/verified") == a["receipt"], "stale verification evidence")
    else:
        check(not (d / "proof/verified").exists(), "unexpected verification receipt")


def proposal_files(proposal, header, proof_names):
    if not proposal.is_dir():
        return {header: proposal.read_bytes()}
    supplied = {p.name: p.read_bytes() for p in proposal.iterdir()}
    check(header in supplied and set(supplied) <= {header, *proof_names},
          "proposal must contain the target header and only permitted proof files")
    return supplied


def experiment(args, out):
    started = time.monotonic()
    deadline = started + args.budget
    cfg = args.project.resolve()
    policy = json.loads(cfg.read_text())
    spec = policy["targets"][args.target]
    check((spec["system"], spec["arch"]) == (platform.system(), platform.machine()),
          "host does not match target")
    cc = shutil.which(os.environ.get("HOST_CC", "cc"))
    clean = Path(os.environ.get("CLEAN", ROOT / "build/clean")).resolve()
    check(cc and clean.is_file(), "build CLean and install a host compiler first")
    flags = FLAGS + spec["flags"]
    proposals = args.candidate or [cfg.parent / p for p in spec["proposals"]]
    sources = [cfg.parent / p for p in policy["inputs"]]
    sources += [ROOT / "toolchain/simd" / n for n in ("bench.h", "Simd.lean")]
    # Read the owner's inputs once, before any candidate gets to run.
    snapshot = {p.name: p.read_bytes() for p in sources}
    check(len(sources) == len(snapshot), "duplicate input basename")
    check(spec["header"] in snapshot and set(policy["proofs"]) <= set(snapshot),
          "unknown proposal input")
    for alias, name in policy.get("aliases", {}).items():
        check(not Path(alias).is_absolute() and ".." not in Path(alias).parts and
              alias not in snapshot, "invalid inclusion alias")
        snapshot[alias] = snapshot[name]
    recipe = (cfg.parent / policy["recipe"]).read_bytes()
    pool = {BASE: {}}
    for i, proposal in enumerate(proposals):
        pool[f"c{i+1}"] = proposal_files(proposal, spec["header"], policy["proofs"])
    version = subprocess.check_output([cc, "--version"], text=True).splitlines()[0]
    lean = os.environ.get("LEAN", "lean")
    lean_version = subprocess.check_output([lean, "--version"], text=True).strip()
    run = dict(lean=lean_version, target=args.target, host=platform.platform(), compiler=version, cc=cc,
               flags=flags, verifier=digest(clean), driver=digest(Path(__file__)),
               policy=policy, budget_s=args.budget, order=list(pool), attempts={},
               screen=[], confirmation=[], proposal_files=[p.name for p in proposals])
    print(out, flush=True)

    def execute(command, cwd, log=None):
        timeout = deadline - time.monotonic()
        if timeout <= 0:
            raise TimeoutError("budget exhausted")
        return subprocess.run(command, cwd=cwd, check=True, timeout=timeout, text=True,
                              stdout=log or subprocess.PIPE, stderr=subprocess.STDOUT).stdout

    def measure(phase, group, rounds):
        # Balanced rotation with a new random starting order for each cycle.
        cycle = group.copy()
        for j in range(rounds):
            if j % len(group) == 0:
                random.SystemRandom().shuffle(cycle)
            for task in policy["tasks"]:
                seed = secrets.randbelow(2**32-1) + 1
                while seed in seeds:
                    seed = secrets.randbelow(2**32-1) + 1
                seeds.add(seed)
                order = cycle[j % len(group):] + cycle[:j % len(group)]
                samples, sums = {}, set()
                for c in order:
                    validate(run, out, c)
                    ns, result = execute(["./test", task, str(seed)], out / c).split()
                    samples[c] = int(ns)
                    sums.add(result)
                check(len(sums) == 1, "different timed results")
                run[phase].append(dict(task=task, seed=seed, order=order, ns=samples,
                                       checksum=sums.pop()))
                save(out / "run.json", run)

    try:
        seeds = set()
        for c, changes in pool.items():
            d = out / c
            src = d / "input"
            src.mkdir(parents=True)
            for name, content in {**snapshot, **changes}.items():
                (src / name).parent.mkdir(exist_ok=True, parents=True)
                (src / name).write_bytes(content)
            manifest = src / "inputs.sha256"
            manifest.write_text("".join(f"{h}  {n}\n" for n, h in files(src).items()))
            project = src / "run.clean"
            project.write_bytes(f"manifest {digest(manifest)} inputs.sha256\n".encode() + recipe)
            a = run["attempts"][c] = dict(inputs=files(src), tested=False, verified=False)
            try:
                with (d / "test.log").open("w") as log:
                    execute([cc, *flags, "test.c", "-o", "../test"], src, log)
                    a["artifact"] = digest(d / "test")
                    execute(["./test"], d, log)
                    validate(run, out, c)
                    a["tested"] = True
            except subprocess.CalledProcessError as e:
                a["failure"] = str(e)
            finally:
                a["test_log"] = digest(d / "test.log")
            save(out / "run.json", run)
        finalists = [c for c in pool if run["attempts"][c]["tested"]]
        check(BASE in finalists, "incumbent failed screening")
        measure("screen", finalists, policy["screen"])
        for c in finalists:
            d, a = out / c, run["attempts"][c]
            before = time.monotonic()
            try:
                with (d / "proof.log").open("w") as log:
                    execute([str(clean), "verify", "input/run.clean", "proof"], d, log)
                copied = files(d / "proof/source")
                check(copied == {n: h for n, h in a["inputs"].items() if n != "run.clean"},
                      "verification and compilation inputs disagree")
                a.update(verified=True, snapshot=copied, receipt=digest(d / "proof/verified"))
            except subprocess.CalledProcessError as e:
                check(not (d / "proof/verified").exists(), "failed proof issued receipt")
                a["failure"] = f"clean verify exited with status {e.returncode}"
            finally:
                a.update(proof_seconds=time.monotonic()-before, proof_log=digest(d / "proof.log"))
                save(out / "run.json", run)
        chosen = select(run)["challenger"]
        if chosen:
            group = [BASE, chosen]
            run["frozen"] = {c: run["attempts"][c]["artifact"] for c in group}
            save(out / "freeze.json", run["frozen"])
            measure("confirmation", group, policy["pairs"])
        for c in finalists:
            validate(run, out, c)
        run["result"] = decide(run)
    except (ValueError, OSError, subprocess.SubprocessError) as e:
        run["result"] = dict(decision="KEEP", reason=str(e), incomplete=True)
    run["elapsed_s"] = time.monotonic() - started
    save(out / "run.json", run)
    (out / "run.sha256").write_text(digest(out / "run.json") + "  run.json\n")
    print(json.dumps(run["result"], indent=2))
    return int(bool(run["result"].get("incomplete")))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, nargs="?")
    parser.add_argument("--target")
    parser.add_argument("--candidate", type=Path, action="append")
    parser.add_argument("--budget", type=float, default=180, help="total seconds")
    parser.add_argument("--replay", type=Path, help="check local snapshots and rescore")
    parser.add_argument("--report", type=Path, help="rescore saved timing JSON only")
    args = parser.parse_args()
    if args.replay or args.report:
        run = json.loads((args.report or args.replay / "run.json").read_text())
        if args.replay:
            check((args.replay / "run.sha256").read_text().split()[0] ==
                  digest(args.replay / "run.json"), "changed experiment record")
            if "frozen" in run:
                check(json.loads((args.replay / "freeze.json").read_text()) == run["frozen"],
                      "changed freeze record")
            for c in run["attempts"]:
                validate(run, args.replay, c)
        if run["result"].get("incomplete"):
            check(run["result"]["decision"] == "KEEP", "incomplete experiment")
            print(json.dumps(run["result"], indent=2))
            return 1
        result = decide(run)
        check(run["result"] == result, "decision disagrees with observations")
        print(json.dumps(result, indent=2))
        return 0
    if not args.project or not args.target or not math.isfinite(args.budget) or args.budget <= 0:
        parser.error("supply a project JSON, --target and a positive --budget in seconds")
    (ROOT / "build").mkdir(exist_ok=True)
    return experiment(args, Path(tempfile.mkdtemp(prefix="optimize.", dir=ROOT / "build")))


if __name__ == "__main__":
    raise SystemExit(main())
