"""Select on public inputs, prove and rebuild, then run exactly one fresh confirmation."""
import csv
import math
import os
import secrets
import shutil
import statistics
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
import bench
import compiler as cc
import differential
import holdout
from compiler import HERE, BLOOD, BUILD, CONTROL, SEARCH, check, digest, read, save, run

TOOLS = list(CONTROL)
TESTS = ["test-grep.sh", "test-jq.sh", "test-tree.sh"]


def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def score(path):
    records = rows(path)
    groups = {}
    for row in records:
        groups.setdefault(row["workload"], []).append(row)
    return {k: statistics.median(int(v["base_ns"])/int(v["candidate_ns"]) for v in g)
            for k, g in groups.items()}


def choose(job, verified):
    picks = {}
    for t in TOOLS:
        ranks = {name: statistics.geometric_mean(score(job / name / (t+".csv")).values())
                 for name in SEARCH if verified[name]["verified"]}
        check(ranks, "no verified proposal")
        picks[t] = max(ranks, key=ranks.get)
    return picks


def proofs(job, data):
    result = {}
    for name in SEARCH:
        root = job / name
        for t in TOOLS:
            bench.judge(job, root / (t+".csv"), False)
            check(digest(root / "build" / t) == data["cases"][name][t]["binary"], "changed screen")
        sub = root / "check"
        params = cc.plan(name, name)
        check(read(root / "plan.json") == params, "changed plan")
        entry = cc.prepare(sub, params)
        for h in cc.ENGINE.values():
            check(digest(sub / "src" / h) == digest(root / "build/verified/source" / h),
                  "proof input differs from screen")
        entry.update(cc.verify(sub))
        print(name, "kernel verification", entry["seconds"], flush=True)
        result[name] = entry
        save(job / "proofs.json", result)
    return result


def native(root):
    folder = root / "build"
    with (root / "tests.txt").open("w") as f:
        for suffix in ("", "-san"):
            if suffix:
                cc.build(root, True)
            print(suffix or "release", differential.test(folder, suffix), file=f, flush=True)
            for name in TESTS:
                tool = "cjq" if name == "test-jq.sh" else "cgrep"
                run(BLOOD, "sh", name, folder / (tool + suffix), stdout=f, stderr=subprocess.STDOUT)


def snapshot(job):
    root = job / "final"
    v = root / "build/verified"
    evidence = ["search.json", "proofs.json", "duel", "bandwidth.csv"]
    for t in TOOLS:
        for name in SEARCH:
            evidence.extend([f"{name}/{t}.csv", f"{name}/{t}-pmu.csv", f"{name}/check/proof.txt",
                             f"{name}/plan.json", f"{name}/tests.json"])
    return dict(inputs=bench.dependencies(), search=bench.paths(job, evidence),
                rules=bench.paths(HERE, ["vote.py", "holdout.py"]),
                tests=bench.paths(BLOOD, TESTS),
                proof=bench.paths(root, ["tests.txt", "proof.txt", "src/run.clean", "src/inputs.sha256",
                                         "build/verified/verified", "build/verified/QueryProof.log"]),
                generated=bench.paths(v, ["source/inputs.sha256", "Search/checked.c", "Query/checked.c",
                                          "Policy/checked.c"]),
                binaries={t: digest(root / "build" / t) for t in TOOLS})


def audit(job):
    freeze = read(job / "freeze.json")
    check(freeze["snapshot"] == snapshot(job), "frozen inputs changed")
    src = job / "final/build/verified/source"
    check(digest(src / "inputs.sha256") == freeze["source"], "wrong snapshot")
    run(src, "sha256sum", "--quiet", "--strict", "-c", "inputs.sha256")
    return freeze


def stage(job):
    data = read(job / "search.json")
    check(all(data[k] == v for k, v in bench.dependencies().items()), "stale input")
    check(bench.paths(job, data["programs"]) == data["programs"], "timer changed")
    cc.controls()
    result = proofs(job, data)
    picks = choose(job, result)
    print("Finalists", picks, flush=True)
    root = job / "final"
    meta = cc.prepare(root, cc.plan(*[picks[t] for t in TOOLS]), True)
    proof = cc.verify(root, True)
    expected = {t: data["cases"][picks[t]][t]["binary"] for t in TOOLS}
    check(cc.build(root) == expected, "final binaries differ from screen")
    native(root)
    capture = snapshot(job)
    check(capture["binaries"] == expected, "changed binary after tests")
    check(all(data[k] == v for k, v in capture["inputs"].items()), "dependencies changed during build")
    save(job / "freeze.json", dict(**meta, selected=picks, cost=proof, snapshot=capture))
    audit(job)
    print("Frozen", expected, flush=True)


def decision(job, path, name):
    report = bench.judge(job, path, True)
    # In addition to the verified vote, veto *any* median slowdown on
    # a public or fresh matched pair series.
    slow = [k for p in (path, job / name / path.name) for k, v in score(p).items() if v < 1]
    ship = report.rstrip().endswith("PROMOTE") and not slow
    return dict(vote=report, regressions=slow, decision="PROMOTE" if ship else "KEEP",
                pairs=digest(path))


def confirm(job):
    frozen = audit(job)
    root = job / "final"
    with (root / "seed").open("x") as f:
        seed = secrets.randbits(128)
        print(seed, file=f)
    holdout.generate(root, seed)
    corpus = sorted(p.name for p in root.iterdir() if p.suffix in (".json", ".ndjson", ".txt")
                    and p.name not in ("proof.txt", "tests.txt"))
    check(len(corpus) == 8, "wrong holdout")
    files = bench.paths(root, corpus)
    check(audit(job) == frozen, "challenger changed")
    bench.challenge(root, job, True)
    check(bench.paths(root, corpus) == files and audit(job) == frozen, "changed during confirmation")
    result = {t: decision(job, root / (t+".csv"), frozen["selected"][t]) for t in TOOLS}
    save(job / "result.json", dict(freeze=digest(job / "freeze.json"), seed=seed, data=files, result=result))
    print({t: v["decision"] for t,v in result.items()})


if __name__ == "__main__":
    functions = {"setup": bench.setup, "screen": bench.screen, "prove": stage, "confirm": confirm}
    if len(sys.argv) != 3 or sys.argv[1] not in functions:
        sys.exit("usage: vote.py setup|screen|prove|confirm JOB")
    functions[sys.argv[1]](Path(sys.argv[2]).resolve())
