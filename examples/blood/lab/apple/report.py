"""After threshold.sh, compare the unchanged bbench suite and the four-way control."""
import csv
import json
from pathlib import Path
from statistics import median

root = Path(__file__).resolve().parent


def read(name):
    return [json.loads(line) for line in (root / name).read_text().splitlines()]


def require(ok, message):
    if not ok:
        raise ValueError(message)


process = {}
with (root / "plain/samples.csv").open() as f:
    for row in csv.DictReader(f):
        task = process.setdefault(row["workload"], {})
        task.setdefault(row["tool"], []).append(int(row["wall_ns"]))

print("| Process workload | Main port ms | Verified ms | Blood ms | Blood / verified |")
print("| --- | ---: | ---: | ---: | ---: |")
for name, task in process.items():
    old, new, blood = [median(task[c])/1e6 for c in ("before", "after", "blood")]
    print(f"| `{name}` | {old:.3f} | {new:.3f} | {blood:.3f} | {blood/new:.3f}× |")

original = read("plain/bbench/samples.jsonl")
extra = read("with-main/samples.jsonl")
require(len(extra) == len(original) == 12, "expected twelve tasks")
expected = (root / "plain/bbench/binaries.sha256").read_text().splitlines()
host = (root / "plain/host.txt").read_text().splitlines()
expected += [line for line in host if "  before/" in line]
require(expected == (root / "with-main/binaries.sha256").read_text().splitlines(),
        "bbench control used different binaries")

print("\n| bbench task | Sink | Verified ms | Blood ms | Blood / verified | Control main ms | Control verified ms | Control Blood ms |")
print("| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |")
for base, control in zip(original, extra):
    for key in ("id", "version", "output", "config", "parity"):
        require(base[key] == control[key], "mismatched " + key)
    rows = control["results"]
    cmds = [r["command"] for r in base["results"]]
    require([r["command"] for r in rows] == cmds + [cmds[1].replace("../c", "../before/c", 1)],
            "unexpected command")
    require(sorted(n for r in rows for n in r["seq"]) == list(range(40)), "bad sequence")
    for row in rows:
        require(len(row["wall_ns"]) == 10 and min(row["wall_ns"]) > 0 and
                abs(median(row["wall_ns"])-row["median_s"]*1e9) < .01, "bad timing set")
    blood, new, _ = [median(r["wall_ns"])/1e6 for r in base["results"]]
    other, candidate, _, old = [median(r["wall_ns"])/1e6 for r in rows]
    print(f'| `{base["id"]}` | {base["output"]} | {new:.3f} | {blood:.3f} | {blood/new:.3f}× |'
          f' {old:.3f} | {candidate:.3f} | {other:.3f} |')
