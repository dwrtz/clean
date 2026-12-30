"""Reuse the frozen Apple worker workloads, sampler and promotion rule."""
import argparse
import random
import secrets
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
WORKERS = HERE.parent / "workers"
sys.path.insert(0, str(WORKERS))
from confirm import decision, verify_pair
from screen import (BLOOD, BUILD, FLAGS, ROOT, SRC, check, compile_tool, digest, inputs,
                    oracle, production, run, sample, save, score)
from stage import read
from trees import SCREEN_SEED, SHAPES, generate, inspect

ARCHIVE = HERE / "results"
CANDIDATES = ("direct", "batch")
CONTROL = "shared"
NAMES = (*CANDIDATES, CONTROL)
MODEL = ("Slots.lean", "slots.c")
REPLAY = BUILD / "tune-replay"


def sources():
    files = [HERE / f for f in (*MODEL, "slots.clean", "batch.patch", "direct.patch",
                                 "trial.py", "native.py")]
    files += [WORKERS / f for f in ("WorkQueue.lean", "model.clean", "stage.py", "confirm.py",
                                    "stress.py", "phases.py")]
    files += [BLOOD / f for f in ("compact.clean", "project.clean", "test-tree.sh", "test-grep.sh")]
    return {**inputs(), **{str(p.relative_to(BLOOD)): digest(p) for p in files}}


def prepare(src, name):
    check(name in CANDIDATES, "unknown candidate")
    for patch in ["batch.patch"] + (["direct.patch"] if name == "direct" else []):
        run(src, "patch", "-s", "-F", "0", "-i", HERE / patch, "tree.h")
    for f in MODEL:
        shutil.copyfile(HERE / f, src / f)
    shutil.copyfile(WORKERS / "WorkQueue.lean", src / "WorkQueue.lean")
    # Pin the proof independently of the C under test, including on mutation runs.
    pin, unit = (HERE / "slots.clean").read_text().splitlines()
    recipe = [pin, (BLOOD / "compact.clean").read_text(), (BLOOD / "project.clean").read_text(),
              (WORKERS / "model.clean").read_text(), unit]
    files = sorted(p for p in src.iterdir() if p.suffix in (".lean", ".c", ".h"))
    ledger = src / "inputs.sha256"
    ledger.write_text("".join(f"{digest(f)}  {f.name}\n" for f in files))
    project = src / "run.clean"
    project.write_text(f"manifest {digest(ledger)} inputs.sha256\n" + "\n".join(recipe) + "\n")
    return dict(source=digest(src / "tree.h"), ledger=digest(ledger), project=digest(project))


def compile_candidate(out, name):
    d = out / ("src-" + name)
    src = d / "build/verified/source"
    shutil.copytree(SRC, src)
    shutil.copytree(SRC.parent / "Search", src.parent / "Search")
    meta = prepare(src, name)
    run(d, "sh", BLOOD / "tune/build.sh", "cgrep", "3-o3", out / name)
    return dict(meta, binary=digest(out / name))


def screen():
    info = production()
    info["generator"] = sources()
    out = Path(tempfile.mkdtemp(prefix="stream.", dir=BUILD))
    print(out, flush=True)
    run(BLOOD, "clang", *FLAGS, "-Ibuild/verified", "tune/loop.c", "-lm", "-o", out / "runner")
    info["runner"] = digest(out / "runner")
    info["generated"] = digest(SRC.parent / "Search/checked.c")
    binaries = {n: compile_tool(out, n) for n in ("stock", CONTROL)}
    prior = read(WORKERS / "results/holdout/freeze.json")
    check({n: v["binary"] for n, v in binaries.items()} == prior["binaries"], "control changed")
    binaries.update({n: compile_candidate(out, n) for n in CANDIDATES})
    info["binaries"] = binaries
    d = out / "screen"
    d.mkdir()
    run(BLOOD, "cp", "-cR", BUILD / "corpus/compiler", d / "compiler")
    info["trees"] = {t: generate(t, SCREEN_SEED, d / t) for t in ("flat", "skew")}
    info["trees"]["compiler"] = inspect(d / "compiler")
    info["oracles"] = oracle(out, d, "screen")
    order = list(NAMES)
    random.SystemRandom().shuffle(order)
    info["order"] = order
    save(out / "screen-freeze.json", info)
    scores = {}
    for n in order:
        scores[n] = sample(out, "screen", n, d)
        print(n, scores[n], flush=True)
    check(all(inspect(d / t) == data for t, data in info["trees"].items()), "changed screen data")
    winner = max(CANDIDATES, key=lambda n: scores[n]["wall"])
    save(out / "screen.json", dict(freeze=digest(out / "screen-freeze.json"),
                                   scores=scores, selected=winner))
    select(out, True)
    print("Selected", winner)


def select(out, live):
    info = read(out / "screen-freeze.json")
    result = read(out / "screen.json")
    runner = out / "runner" if live else REPLAY
    check(info["generator"] == sources() and result["freeze"] == digest(out / "screen-freeze.json")
          and sorted(info["order"]) == sorted(NAMES), "changed screen")
    if live:
        expected = production()
        expected["generator"] = sources()
        check(all(info[k] == v for k, v in expected.items()) and digest(runner) == info["runner"]
              and digest(SRC.parent / "Search/checked.c") == info["generated"], "changed toolchain")
        for n, meta in info["binaries"].items():
            src = out / ("src-" + n) / "build/verified/source"
            check(digest(out / n) == meta["binary"] and digest(src / "tree.h") == meta["source"],
                  "changed binary or source")
            if n in CANDIDATES:
                run(src, "sha256sum", "--quiet", "--strict", "-c", "inputs.sha256")
                check(digest(src / "inputs.sha256") == meta["ledger"]
                      and digest(src / "run.clean") == meta["project"], "changed candidate inputs")
    scores = {n: score(runner, "screen", out / (n + ".csv")) for n in NAMES}
    winner = max(CANDIDATES, key=lambda n: scores[n]["wall"])
    check(result["scores"] == scores and winner == result["selected"], "wrong screen winner")
    return info, winner


def snapshot(root, info, name):
    b = root / "build"
    v = b / "verified"
    src = v / "source"
    run(src, "sha256sum", "--quiet", "--strict", "-c", "inputs.sha256")
    expected = info["binaries"][name]
    check(digest(src / "inputs.sha256") == expected["ledger"] and
          digest(src / "tree.h") == expected["source"] and digest(b / "cgrep") == expected["binary"]
          and digest(v / "Search/checked.c") == info["generated"], "different verified CLI")
    for unit in ("Search", "Query", "Policy", "Slots"):
        check(digest(src / (unit.lower() + ".c")) == digest(v / unit / "input.c"),
              "different verified unit " + unit)
    return {p: digest(b / p) for p in ("cgrep", "verified/verified", "verified/source/inputs.sha256",
          "verified/Search/checked.c", "verified/WorkQueue.log", "verified/Slots/checked.c",
          "verified/Slots/audit.log", "verified/Slots/translation.log")}


def stage(out, root, live):
    info, name = select(out, live)
    check(digest(SRC / "inputs.sha256") == info["ledger"] and
          digest(BUILD / "cgrep") == info["binaries"]["stock"]["binary"], "production changed")
    src = root / "src"
    shutil.copytree(SRC, src)
    meta = prepare(src, name)
    check(all(info["binaries"][name][k] == v for k, v in meta.items()), "reconstruction failed")
    v = root / "build/verified"
    v.parent.mkdir()
    log = root / "proof.txt"
    start = time.monotonic()
    try:
        with log.open("x") as f:
            run(root, ROOT / "build/clean", "verify", "src/run.clean", v,
                stdout=f, stderr=subprocess.STDOUT)
    finally:
        seconds = time.monotonic() - start
        log.write_text(log.read_text().replace(str(root) + "/", ""))
        save(root / "verification.json", dict(proof_seconds=seconds, log=digest(log)))
    run(root, "sh", BLOOD / "tune/build.sh", "cgrep", "3-o3", root / "build/cgrep")
    record = dict(name=name, snapshot=snapshot(root, info, name), **read(root / "verification.json"))
    save(root / "proof.json", record)
    if not live:
        check(record["snapshot"] == read(out / "holdout/freeze.json")["proof"]["snapshot"],
              "wrong proof or artifact on rebuild")
    print(f"Verified {name} in {seconds:.3f} s, matched timed binary", flush=True)
    import native
    native.exercise(root, name)


def freeze(out):
    info, name = select(out, True)
    root = out / "trial"
    proof = read(root / "proof.json")
    check(proof["name"] == name and proof["snapshot"] == snapshot(root, info, name)
          and proof["log"] == digest(root / "proof.txt"), "stale project proof")
    stress = read(root / "stress.json")
    check(stress["binary"] == proof["snapshot"]["cgrep"] and stress["script"] == digest(HERE / "native.py")
          and stress["source"] == info["binaries"][name]["source"], "stale tests")
    return dict(selected=name, proof=proof, stress=stress, runner=info["runner"],
                screen=digest(out / "screen.json"),
                binaries={k: info["binaries"][k]["binary"] for k in ("stock", name)})


def confirm(out):
    meta = freeze(out)
    name = meta["selected"]
    dest = out / "holdout"
    dest.mkdir()
    save(dest / "result.json", dict(incomplete=True, decision="KEEP"))
    for key in ("runner", "stock"):
        shutil.copy2(out / key, dest / key)
    shutil.copy2(out / "trial/build/cgrep", dest / name)
    verify_pair(dest, meta)
    save(dest / "freeze.json", meta)
    before = digest(dest / "freeze.json")
    # Disjoint from the earlier worker experiment's top-bit-set seeds.
    seeds = {t: 2**62 + secrets.randbits(62) for t in SHAPES}
    check(len(set(seeds.values())) == len(SHAPES), "seed collision")
    save(dest / "seeds.json", seeds)
    d = dest / "corpus"
    d.mkdir()
    data = dict(freeze=before, seeds=seeds, trees={t: generate(t, seeds[t], d / t) for t in SHAPES},
                oracles=oracle(dest, d, "holdout"))
    save(dest / "inputs.json", data)
    print("Frozen pair and independent trees in", dest, flush=True)
    verify_pair(dest, meta)
    sample(dest, "holdout", name, d)
    verify_pair(dest, meta)
    check(meta == freeze(out) and before == digest(dest / "freeze.json") and
          read(dest / "seeds.json") == seeds and read(dest / "inputs.json") == data and
          all(inspect(d / t) == v for t, v in data["trees"].items()) and
          all(digest(d / "oracle" / k) == v for k, v in data["oracles"].items()), "changed confirmation")
    result = decision(dest / "runner", dest / (name + ".csv"))
    save(dest / "result.json", result)
    print(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["screen", "verify", "confirm", "reproduce"])
    parser.add_argument("job", nargs="?", type=Path)
    args = parser.parse_args()
    if args.action in ("verify", "confirm"):
        check(args.job is not None, "supply the fresh screen directory")
        folder = args.job.resolve()
        if args.action == "verify":
            stage(folder, folder / "trial", True)
        else:
            confirm(folder)
    elif args.action == "screen":
        screen()
    else:
        folder = Path(tempfile.mkdtemp(dir=BUILD, prefix="stream-rebuild."))
        print("Reproducing in", folder, flush=True)
        stage(ARCHIVE, folder, False)
