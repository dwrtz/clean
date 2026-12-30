"""Isolate directory open cost on the public compiler tree. No tuning inputs."""
import argparse
import csv
import random
import subprocess
import sys
from pathlib import Path
from statistics import median

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
WORKERS = HERE.parent / "workers"
sys.path.insert(0, str(WORKERS))
from screen import BUILD, FLAGS, check, digest, run, save
from stage import read
from trees import inspect

PEERS = (("idle", 0), ("cpu", 5), ("read", 5), ("stat", 5), ("dup", 5),
         ("open", 1), ("open", 2), ("open", 3), ("open", 4), ("open", 5), ("remote", 5))
ROUNDS = 12
CORPUS = BUILD / "corpus/compiler"
FIELDS = "round,position,mode,peers,dirs,open_ns,total_ns,cpu_ns,background_ops"


def schedule():
    rng = random.Random(73655)
    for i in range(-1, ROUNDS):
        order = list(PEERS)
        rng.shuffle(order)
        for j, (mode, n) in enumerate(order):
            yield i, j, mode, n


def source():
    return {p: digest(HERE / p) for p in ("probe.c", "probe.py")}


def report(d):
    meta = read(d / "probe.json")
    check(meta["source"] == source() and meta["data"] == digest(d / "probe.csv")
          and meta["tree"] == read(WORKERS / "results/screen-freeze.json")["trees"]["compiler"],
          "stale probe")
    with (d / "probe.csv").open() as f:
        r = csv.DictReader(f)
        check(r.fieldnames == FIELDS.split(","), "bad probe columns")
        rows = [(int(x["round"]), int(x["position"]), x["mode"], int(x["peers"]),
                 int(x["dirs"]), int(x["open_ns"]), int(x["total_ns"]), int(x["cpu_ns"]),
                 int(x["background_ops"])) for x in r]
    check([x[:4] for x in rows] == [x for x in schedule() if x[0] >= 0], "bad probe schedule")
    for _, _, _, n, count, elapsed, total, cpu, ops in rows:
        check(count == 570 and 0 < elapsed <= total and cpu > 0 and ops >= n
              and (n > 0 or ops == 0), "bad probe record")
    print("Load     Peers    Open ms   Cycle ms     CPU ms   Peer operations")
    for mode, n in PEERS:
        trials = [x for x in rows if x[2:4] == (mode, n)]
        values = [median(x[i] for x in trials) / 3e6 for i in (5, 6, 7)]
        print(f"{mode:8} {n:5}" + "".join(f"{v:11.3f}" for v in values)
              + f"{median(x[8] for x in trials):18.1f}")


def collect(d):
    d.mkdir()
    target = d / "probe"
    tree = inspect(CORPUS)
    check(tree == read(WORKERS / "results/screen-freeze.json")["trees"]["compiler"],
          "wrong compiler corpus")
    run(d, "clang", *FLAGS, HERE / "probe.c", "-pthread", "-o", target)
    meta = dict(source=source(), tree=tree, binary=digest(target), flags=FLAGS + ["-pthread"],
                compiler=subprocess.check_output(["clang", "--version"], text=True).splitlines()[0])
    samples = d / "probe.csv"
    with samples.open("x") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(FIELDS.split(","))
        for i, j, mode, n in schedule():
            line = subprocess.check_output([target, CORPUS, mode, str(n)], text=True, timeout=15)
            if i >= 0:
                writer.writerow((i, j, mode, n, *line.strip().split(",")))
    check(inspect(CORPUS) == tree and meta["source"] == source()
          and meta["binary"] == digest(target), "changed probe inputs")
    save(d / "probe.json", dict(meta, data=digest(samples)))
    report(d)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--collect", type=Path)
    args = p.parse_args()
    if args.collect:
        collect(args.collect.resolve())
    else:
        report(HERE / "results")
