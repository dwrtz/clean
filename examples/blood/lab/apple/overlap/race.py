"""Score two four-worker schedulers. Keep the previous experiments immutable."""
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
import widths
import capacity
from widths import (HERE, BLOOD, BUILD, REPLAY, SRC, check, digest, generate, inspect,
                    oracle, production, read, run, sample, save, score, trial)
import native
from confirm import decision, verify_pair
from trees import SHAPES

RESULTS = HERE / "results"
CANDIDATES = {"burst": "batch", "eager": "direct"}
CLAIM = ("claim.c", "Claim.lean")
VERIFY = trial.ROOT / "build/clean"


def inputs():
    extra = ("race.py", "widths.py", "capacity.py", "check.sh", "claim.clean", "claim.patch", *CLAIM)
    return {**trial.sources(), **{str((HERE / p).relative_to(BLOOD)): digest(HERE / p)
                                for p in extra}}


def recipe(src, name):
    # Keep both earlier pinned contracts and the whole 22-unit recipe.
    trial.prepare(src, CANDIDATES[name])
    run(src, "patch", "-s", "-F", "0", "-i", HERE / "claim.patch", "tree.h")
    # Some patch versions leave a backup when applying at an offset.
    (src / "tree.h.orig").unlink(missing_ok=True)
    for f in CLAIM:
        shutil.copyfile(HERE / f, src / f)
    pin, unit = (HERE / "claim.clean").read_text().splitlines()
    return (src / "run.clean").read_text().split("\n", 1)[1], pin, unit


def project(body, pin, unit, ledger):
    return f"manifest {ledger} inputs.sha256\n{pin}\n{body}{unit}\n"


def prepare(src, name):
    parts = recipe(src, name)
    files = sorted(p for p in src.iterdir() if p.suffix in (".lean", ".c", ".h"))
    ledger = src / "inputs.sha256"
    ledger.write_text("".join(f"{digest(p)}  {p.name}\n" for p in files))
    config = src / "run.clean"
    config.write_text(project(*parts, digest(ledger)))
    return dict(ledger=digest(ledger), project=digest(config), source=digest(src / "tree.h"))


def valid(src, meta):
    run(src, "sha256sum", "--quiet", "--strict", "-c", "inputs.sha256")
    check(digest(src / "tree.h") == meta["source"] and digest(src / "inputs.sha256") == meta["ledger"]
          and digest(src / "run.clean") == meta["project"], "different candidate inputs")


def screen(out):
    info = widths.setup(out)
    info["generator"] = inputs()
    for name in CANDIDATES:
        base = out / ("src-" + name)
        src = base / "build/verified/source"
        shutil.copytree(SRC, src)
        shutil.copytree(SRC.parent / "Search", src.parent / "Search")
        data = prepare(src, name)
        run(base, "sh", BLOOD / "tune/build.sh", "cgrep", "3-o3", out / name)
        info["binaries"][name] = dict(data, binary=digest(out / name))
    order = list(CANDIDATES)
    random.SystemRandom().shuffle(order)
    info["order"] = order
    save(out / "screen-freeze.json", info)
    scores = {}
    for name in order:
        scores[name] = sample(out, "screen", name, out / "screen")
        print(name, scores[name], flush=True)
    check(all(inspect(out / "screen" / t) == val for t, val in info["trees"].items())
          and all(digest(out / "screen/oracle" / k) == h for k, h in info["oracles"].items()),
          "changed public data")
    winner = max(CANDIDATES, key=lambda k: scores[k]["wall"])
    save(out / "screen.json", dict(freeze=digest(out / "screen-freeze.json"),
                                   selected=winner, scores=scores))
    select(out, True)
    print("Selected", winner)


def select(out, live):
    info, result = read(out / "screen-freeze.json"), read(out / "screen.json")
    check(info["generator"] == inputs() and result["freeze"] == digest(out / "screen-freeze.json")
          and sorted(info["order"]) == sorted(CANDIDATES)
          and set(info["binaries"]) == {"stock", *CANDIDATES}, "changed screen")
    driver = out / "runner" if live else REPLAY
    if live:
        current = production()
        current["generator"] = inputs()
        check(all(info[k] == v for k, v in current.items()) and digest(driver) == info["runner"]
              and digest(SRC.parent / "Search/checked.c") == info["generated"]
              and digest(BUILD / "cgrep") == info["binaries"]["stock"]["binary"], "changed baseline")
        for name, meta in info["binaries"].items():
            v = out / ("src-" + name) / "build/verified"
            check(digest(out / name) == meta["binary"] and digest(v / "Search/checked.c") == info["generated"]
                  and digest(v / "source/tree.h") == meta["source"], "changed screen artifact")
            if name in CANDIDATES:
                valid(v / "source", meta)
    scores = {n: score(driver, "screen", out / (n + ".csv")) for n in CANDIDATES}
    name = max(CANDIDATES, key=lambda k: scores[k]["wall"])
    check(result["scores"] == scores and result["selected"] == name, "wrong screen winner")
    return info, name


def snapshot(root, info, name):
    result = trial.snapshot(root, info, name)
    v = root / "build/verified"
    check(digest(v / "Claim/input.c") == digest(v / "source/claim.c"), "wrong claim input")
    for f in ("checked.c", "audit.log", "translation.log"):
        result["verified/Claim/" + f] = digest(v / "Claim" / f)
    return result


def stage(out, root, live):
    info, name = select(out, live)
    check(digest(SRC / "inputs.sha256") == info["ledger"] and
          digest(BUILD / "cgrep") == info["binaries"]["stock"]["binary"], "production changed")
    src = root / "src"
    shutil.copytree(SRC, src)
    meta = prepare(src, name)
    check(meta == {k: info["binaries"][name][k] for k in meta}, "reconstruction failed")
    v = root / "build/verified"
    v.parent.mkdir()
    log = root / "proof.txt"
    start = time.monotonic()
    try:
        with log.open("x") as f:
            run(root, VERIFY, "verify", "src/run.clean", v, stdout=f, stderr=subprocess.STDOUT)
    finally:
        seconds = time.monotonic() - start
        log.write_text(log.read_text().replace(str(root) + "/", ""))
        save(root / "verification.json", dict(proof_seconds=seconds, log=digest(log)))
    run(root, "sh", BLOOD / "tune/build.sh", "cgrep", "3-o3", root / "build/cgrep")
    record = dict(name=name, snapshot=snapshot(root, info, name), **read(root / "verification.json"))
    save(root / "proof.json", record)
    if not live:
        expected = read(out / "holdout/freeze.json")["proof"]
        check(all(record[k] == expected[k] for k in ("name", "snapshot", "log")), "different proof or binary")
    print(f"Verified {name} in {seconds:.3f} s, matched timed binary", flush=True)
    native.exercise(root, name)
    capacity.exercise(root)


def freeze(out):
    info, name = select(out, True)
    root = out / "trial"
    proof = read(root / "proof.json")
    valid(root / "src", info["binaries"][name])
    check(proof["name"] == name and proof["snapshot"] == snapshot(root, info, name)
          and proof["log"] == digest(root / "proof.txt"), "stale project proof")
    stress = read(root / "stress.json")
    check(stress["binary"] == proof["snapshot"]["cgrep"] and stress["script"] == digest(trial.HERE / "native.py")
          and stress["source"] == info["binaries"][name]["source"], "stale tests")
    audit = read(root / "capacity.json")
    capacity.validate(audit)
    check(audit["source"] == stress["source"], "different worker test source")
    return dict(selected=name, proof=proof, stress=stress, capacity=audit, runner=info["runner"],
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
    # Earlier experiments use [2^62, 2^64). Never revisit a confirmation.
    seeds = {t: 2**61 + secrets.randbits(61) for t in SHAPES}
    check(len(set(seeds.values())) == len(SHAPES), "seed collision")
    save(dest / "seeds.json", seeds)
    d = dest / "corpus"
    d.mkdir()
    data = dict(freeze=before, seeds=seeds, trees={t: generate(t, seeds[t], d / t) for t in SHAPES},
                oracles=oracle(dest, d, "holdout"))
    save(dest / "inputs.json", data)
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
    if args.action == "screen":
        dest = Path(tempfile.mkdtemp(prefix="overlap.", dir=BUILD)) / "run"
        print(dest, flush=True)
        screen(dest)
    elif args.action == "reproduce":
        dest = Path(tempfile.mkdtemp(prefix="overlap-rebuild.", dir=BUILD))
        print("Reproducing in", dest, flush=True)
        stage(RESULTS, dest, False)
    else:
        check(args.job is not None, "supply a fresh job directory")
        folder = args.job.resolve()
        if args.action == "verify":
            stage(folder, folder / "trial", True)
        else:
            confirm(folder)
