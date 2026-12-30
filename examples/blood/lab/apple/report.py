"""After threshold.sh, compare the unchanged bbench suite and the four-way control."""
import csv
import json
import sys
from pathlib import Path
from statistics import median

walkers = ("workers", "stream", "overlap", "handoff")
choices = ["fused", "five", "adaptive", "compact", "compact-initial", "layout",
           *walkers, *(w + "-main" for w in walkers)]
if sys.argv[1:] and sys.argv[1:] not in [["--" + option] for option in choices]:
    raise SystemExit("usage: report.py [" + " | ".join("--" + option for option in choices) + "]")
archive = Path(__file__).resolve().parent
name = sys.argv[1][2:] if sys.argv[1:] else ""
compact = name in ("compact", "compact-initial")
main_control = name.endswith("-main")
project = "compact" if compact else name.split("-")[0]
root = archive / project
if name == "compact-initial":
    root = root / "initial"
if project in walkers:
    root = root / "results"
    if main_control:
        root = root / "main-port"
adaptive = project in ("adaptive", "layout", "compact", *walkers)
prior = "Previous" if compact else "Production" if adaptive and not main_control else "Main port"
label = "Winner" if compact else "Trial" if adaptive or name == "five" else "Verified"
if project == "handoff":
    prior = "Main port" if main_control else "M4"
    label = "Challenger"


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

print(f"| Process workload | {prior} ms | {label} ms | Blood ms | Blood / {label.lower()} |")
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

control_name = prior.lower() if adaptive else "main"
print(f"\n| bbench task | Sink | {label} ms | Blood ms | Blood / {label.lower()} |"
      f" Control {control_name} ms | Control {label.lower()} ms | Control Blood ms |")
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


def binaries(lines):
    return {line[66:]: line[:64] for line in lines if line[64:66] == "  "}


def reads():
    with (root / "reads.csv").open() as f:
        samples = list(csv.DictReader(f))
    require(len(samples) == 8*(14+4), "incomplete file I/O experiment")
    print("\n| Walker | Elapsed ms | Enumeration ms | Open/read ms | Scan ms | Format ms | Retired ms |")
    print("| --- | ---: | ---: | ---: | ---: | ---: | ---: |")
    for mode, workers in (("single", 1), ("stock", 6)):
        for suffix in ("", "-128k", "-path", "-path-128k"):
            name = mode + suffix
            times = []
            for flag, rounds, fields in (
                ("0", 14, ["wall_ns"]),
                ("1", 4, ["enum_ns", "io_ns", "scan_ns", "format_ns", "retired_ns"]),
            ):
                data = [r for r in samples if r["case"] == name and r["profile"] == flag]
                require([int(r["round"]) for r in data] == list(range(rounds))
                        and all(int(r["workers"]) == workers and int(r["wall_ns"]) > 0
                                and r["early"] == r["late"] == r["wait_ns"] == "0" for r in data),
                        "bad timing set for " + name)
                times.extend(median(int(r[k]) for r in data)/1e6 for k in fields)
            print("| `" + name + "` | " + " | ".join(f"{v:.3f}" for v in times) + " |")


if adaptive:
    if project in walkers:
        freeze = json.loads((archive / project / "results/holdout/freeze.json").read_text())
        trial = dict(before=freeze["binaries"]["stock"], after=freeze["binaries"][freeze["selected"]])
        if main_control:
            original = binaries((archive / "plain/host.txt").read_text().splitlines())
            trial["before"] = original["before/cgrep"]
            production = binaries((root.parent / "plain/host.txt").read_text().splitlines())
            production["before/cgrep"] = trial["before"]
            require(binaries(host) == production, "main control changed more than the baseline")
    else:
        freeze = archive.parents[1] / project / "results/apple/cli-freeze.json"
        trial = json.loads(freeze.read_text())["binaries"]
    installed = binaries(host)
    require(installed["cgrep"] == trial["after"] and installed["before/cgrep"] == trial["before"]
            and installed["cjq"] == installed["before/cjq"],
            "different executables in the holdout and Blood runs")

if sys.argv[1:] == ["--five"]:
    freeze = archive.parents[1] / "five/results/apple/cli-freeze.json"
    trial = json.loads(freeze.read_text())["binaries"]
    earlier = binaries((archive / "fused/plain/host.txt").read_text().splitlines())
    require(binaries(host)["cgrep"] == trial["after"] and earlier["cgrep"] == trial["before"],
            "different executables in the CLI confirmation and Blood runs")

if sys.argv[1:] == ["--fused"]:
    control = binaries((root / "change/host.txt").read_text().splitlines())
    main = binaries(host)
    previous = binaries((archive / "plain/host.txt").read_text().splitlines())
    main["before/cgrep"] = previous["cgrep"]
    require(main == control, "incumbent control used different executables")
    reads()
