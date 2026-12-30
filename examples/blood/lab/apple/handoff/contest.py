"""One interleaved public comparison, then one sealed two-way holdout."""
import argparse
import csv
import secrets
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from statistics import geometric_mean, median

sys.dont_write_bytecode = True
from recipes import (ARMS, BLOOD, BUILD, HERE, LEGACY, OPEN, PREV, RESULTS, SRC, check,
                     digest, header, inputs, race, read, run, save, trial, valid, widths)
import handles
import release

TASKS = ("public", "rare", "flat", "skew")
COLUMNS = "workload,round,position,arm,wall_ns,cpu_us,stdout_bytes".split(",")


def incumbent():
    pin = (PREV / "approved.sha256").read_text().strip()
    info, name = release.approved(PREV / "results", pin)
    release.control(info)
    release.verify(release.managed_root(release.LINK), info, name, pin)
    return info["binaries"][name]


def prepare(out):
    control = incumbent()
    info = widths.setup(out)
    info.update(generator=inputs(), arms=list(ARMS), sizes={
        k: (out / "screen/oracle" / (k + ".stdout")).stat().st_size for k in TASKS})
    run(BLOOD, "clang", *widths.FLAGS, "-Itune", "-Ibuild/verified", HERE / "match.c",
        "-lm", "-o", out / "match")
    info["match"] = digest(out / "match")
    for name in ARMS:
        root = out / ("src-" + name)
        src = root / "build/verified/source"
        shutil.copytree(SRC, src)
        shutil.copytree(SRC.parent / "Search", src.parent / "Search")
        data = header(src, name)
        run(root, "sh", BLOOD / "tune/build.sh", "cgrep", "3-o3", out / name)
        info["binaries"][name] = dict(data, binary=digest(out / name))
    check(info["binaries"]["m4"] == control, "M4 release did not reproduce")
    save(out / "screen-freeze.json", info)
    guard(out, True)


def guard(out, live):
    info = read(out / "screen-freeze.json")
    prev = read(PREV / "results/screen-freeze.json")
    old = read(PREV / "results/widths/widths.json")["binaries"]["batch4"]
    bins = info["binaries"]
    check(info["generator"] == inputs() and info["arms"] == list(ARMS)
          and set(bins) == {"stock", *ARMS} and bins["m4"] == prev["binaries"]["eager"]
          and bins["burst"] == prev["binaries"]["burst"] and bins["stock"] == prev["binaries"]["stock"]
          and all(bins["batch4"][k] == v for k, v in old.items())
          and all(info[k] == prev[k] for k in ("ledger", "receipt", "generated", "recipe", "flags",
              "runner", "compiler", "reference", "trees", "oracles", "target")), "changed controls")
    if live:
        current = race.production()
        current["generator"] = inputs()
        check(all(info[k] == v for k, v in current.items())
              and all(digest(out / k) == info[k] for k in ("runner", "match"))
              and digest(BUILD / "m4/cgrep") == bins["m4"]["binary"]
              and digest(BUILD / "cgrep") == bins["stock"]["binary"]
              and digest(SRC.parent / "Search/checked.c") == info["generated"], "changed build")
        for name, meta in bins.items():
            v = out / ("src-" + name) / "build/verified"
            check(digest(out / name) == meta["binary"] and digest(v / "Search/checked.c") == info["generated"]
                  and digest(v / "source/tree.h") == meta["source"], "changed artifact")
            if name != "stock":
                valid(v / "source", name, meta)
    return info


def corpus(d, info):
    check(all(race.inspect(d / t) == v for t, v in info["trees"].items())
          and all(digest(d / "oracle" / f) == h for f, h in info["oracles"].items()),
          "corpus or expected output changed")


def ranking(out, info):
    with (out / "matched.csv").open() as f:
        rows = csv.reader(f)
        check(next(rows) == COLUMNS, "bad matched header")
        groups = {}
        for i, task in enumerate(TASKS):
            data = {n: [] for n in ARMS}
            for r in range(24):
                for p, off in enumerate((0, 1, -1, 2, -2, 3)):
                    idx = (off + i + r) % len(ARMS)
                    row = next(rows, [])
                    check(len(row) == 7 and row[0] == task and all(s.isdecimal() for s in row[1:])
                          and list(map(int, row[1:4])) == [r, p, idx]
                          and min(map(int, row[4:])) > 0 and int(row[6]) == info["sizes"][task],
                          "wrong order, incomplete sample or changed output")
                    data[ARMS[idx]].append((int(row[4]), int(row[5])))
            groups[task] = data
        check(next(rows, None) is None, "extra matched rows")

    def task_result(d, n):
        pairs = list(zip(d["m4"], d[n]))
        return dict(ns=median(b[0] for _, b in pairs), wins=sum(a[0] > b[0] for a, b in pairs),
                    wall=median(a[0] / b[0] for a, b in pairs),
                    cpu=median(a[1] / b[1] for a, b in pairs))

    def stats(n):
        tasks = {t: task_result(d, n) for t, d in groups.items()}
        scores = {k: round(geometric_mean(row[k] for row in tasks.values()), 9)
                  for k in ("ns", "wall", "cpu")}
        return dict(tasks=tasks, **scores)

    scores = {n: stats(n) for n in ARMS}
    winner = max(ARMS[1:], key=lambda n: scores[n]["wall"])
    return dict(selected=winner, scores=scores, freeze=digest(out / "screen-freeze.json"),
                sample=digest(out / "matched.csv"))


def screen(out):
    info = guard(out, True)
    d = out / "screen"
    corpus(d, info)
    with (out / "matched.csv").open("x") as f:
        run(d, out / "match", *(out / n for n in ARMS), stdout=f)
    corpus(d, info)
    check(info == guard(out, True), "changed screen")
    result = ranking(out, info)
    save(out / "screen.json", result)
    for name, s in result["scores"].items():
        print(f"{name:8} {s['ns']/1e6:.4f} ms  {s['wall']:.4f}x wall  {s['cpu']:.4f}x CPU")
    print("Selected", result["selected"])


def select(out, live):
    info = guard(out, live)
    result = ranking(out, info)
    check(result == read(out / "screen.json"), "ranking differs from matched rows")
    return info, result["selected"]


def units(name):
    if name in LEGACY:
        return ("Slots", "Legacy")
    return ("Slots", "Claim", "Transfer") if name in OPEN else ("Slots", "Claim")


def snapshot(root, info, name):
    result = trial.snapshot(root, info, name)
    v = root / "build/verified"
    for unit in units(name):
        check(digest(v / unit / "input.c") == digest(v / "source" / (unit.lower() + ".c")),
              "wrong translation input")
        for f in ("checked.c", "audit.log", "translation.log"):
            result["verified/" + unit + "/" + f] = digest(v / unit / f)
    if name in OPEN:
        result["verified/Ownership.log"] = digest(v / "Ownership.log")
    return result


def stage(out, name, root, live):
    info, _ = select(out, live)
    if not live:
        release.control(info)
    src = root / "src"
    shutil.copytree(SRC, src)
    data = header(src, name)
    check(all(info["binaries"][name][k] == v for k, v in data.items()), "different source")
    v = root / "build/verified"
    v.parent.mkdir()
    log = root / "proof.txt"
    start = time.monotonic()
    try:
        with log.open("x") as f:
            run(root, race.VERIFY, "verify", "src/run.clean", v, stdout=f, stderr=subprocess.STDOUT)
    finally:
        seconds = time.monotonic() - start
        log.write_text(log.read_text().replace(str(root) + "/", ""))
        save(root / "verification.json", dict(proof_seconds=seconds, log=digest(log)))
    run(root, "sh", BLOOD / "tune/build.sh", "cgrep", "3-o3", root / "build/cgrep")
    record = dict(name=name, snapshot=snapshot(root, info, name), **read(root / "verification.json"))
    save(root / "proof.json", record)
    if not live:
        expected = read(out / "proofs" / name / "proof.json")
        check(all(record[k] == expected[k] for k in ("snapshot", "name", "log")), "rebuild differs")
    print(f"Verified {name} in {seconds:.3f} s, matched timed executable", flush=True)
    race.native.exercise(root, name)
    if name not in LEGACY:
        race.capacity.exercise(root)
    if name in OPEN:
        handles.exercise(root, name)


def freeze(out):
    info, name = select(out, True)
    check(info["binaries"]["m4"] == incumbent(), "changed incumbent")
    tests = {}
    for n in ARMS[1:]:
        root = out / "proofs" / n
        proof = read(root / "proof.json")
        valid(root / "src", n, info["binaries"][n])
        check(proof["name"] == n and proof["snapshot"] == snapshot(root, info, n)
              and proof["log"] == digest(root / "proof.txt"), "stale verification")
        tests[n] = qualification(root, info, n)
    return dict(selected=name, screen=digest(out / "screen.json"), runner=info["runner"],
                tests=tests, binaries=dict(stock=info["binaries"]["m4"]["binary"],
                                           **{name: info["binaries"][name]["binary"]}))


def qualification(root, info, name):
    files = ["proof", "stress"]
    meta = info["binaries"][name]
    stress = read(root / "stress.json")
    check(stress["name"] == name and stress["source"] == meta["source"]
          and stress["binary"] == meta["binary"] and stress["script"] == digest(trial.HERE / "native.py")
          and (stress["regular"], stress["tsan"], stress["remainder"]) == (24, 5, 9), "stale stress test")
    stats = stress["results"]
    check(stats["retire"]["early"] and stats["retire"]["late"] and stats["wait"]["observed"]
          and stats["wait"]["early"] == stats["wait"]["late"] == 0 and stats["wait"]["claimed"] == 6
          and stats["saturated"]["claimed"] == 65 and stats["saturated"]["full"], "missing stress cases")
    if name not in LEGACY:
        files.append("capacity")
        audit = read(root / "capacity.json")
        race.capacity.validate(audit)
        check(audit["source"] == meta["source"], "wrong capacity test")
    if name in OPEN:
        files.append("handles")
        audit = read(root / "handles.json")
        handles.validate(audit, name)
        check(audit["source"] == meta["source"], "wrong descriptor test")
    return {f: digest(root / (f + ".json")) for f in files}


def confirm(out):
    meta = freeze(out)
    dest = out / "holdout"
    dest.mkdir()
    save(dest / "result.json", dict(incomplete=True, decision="KEEP"))
    name = meta["selected"]
    shutil.copy2(out / "runner", dest / "runner")
    shutil.copy2(out / "m4", dest / "stock")
    shutil.copy2(out / "proofs" / name / "build/cgrep", dest / name)
    race.verify_pair(dest, meta)
    save(dest / "freeze.json", meta)
    before = digest(dest / "freeze.json")
    seeds = {t: 2**60 + secrets.randbits(60) for t in race.SHAPES}
    check(len(set(seeds.values())) == len(seeds), "seed collision")
    save(dest / "seeds.json", seeds)
    d = dest / "corpus"
    d.mkdir()
    data = dict(freeze=before, seeds=seeds, trees={t: race.generate(t, seeds[t], d / t) for t in seeds},
                oracles=race.oracle(dest, d, "holdout"))
    save(dest / "inputs.json", data)
    race.verify_pair(dest, meta)
    race.sample(dest, "holdout", name, d)
    race.verify_pair(dest, meta)
    corpus(d, data)
    check(meta == freeze(out) and before == digest(dest / "freeze.json")
          and data == read(dest / "inputs.json") and seeds == read(dest / "seeds.json"),
          "changed confirmation")
    result = race.decision(dest / "runner", dest / (name + ".csv"))
    save(dest / "result.json", result)
    print(result)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=["prepare", "screen", "verify", "confirm", "reproduce"])
    p.add_argument("job", type=Path, nargs="?")
    p.add_argument("--arm", choices=ARMS[1:])
    args = p.parse_args()
    if args.action == "reproduce":
        for n in ((args.arm,) if args.arm else ARMS[1:]):
            stage(RESULTS, n, Path(tempfile.mkdtemp(dir=BUILD, prefix="rebuild-" + n + ".")), False)
    else:
        check(args.job is not None, "specify a new job path under build/")
        folder = args.job.resolve()
        if args.action == "verify":
            for n in ((args.arm,) if args.arm else ARMS[1:]):
                stage(folder, n, folder / "proofs" / n, True)
        else:
            {"prepare": prepare, "screen": screen, "confirm": confirm}[args.action](folder)
