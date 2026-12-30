"""Derive the time budgets, bandwidth diagnostics and all promotion numbers."""
import json
import statistics as st
import sys

sys.dont_write_bytecode = True
from compiler import CONTROL, HERE, SEARCH, check, read
from vote import rows

ROOT = HERE / "results"


def group(path, column="workload"):
    g = {}
    for row in rows(path):
        g.setdefault(row[column], []).append(row)
    return g


def med(group, column, tool=None):
    return st.median(int(r[column]) for r in group if tool is None or r["tool"] == tool)


def table(header, data):
    print("\n| " + " | ".join(header) + " |")
    print("| --- |" + " ---: |"*(len(header)-1))
    for entry in data:
        print("| " + " | ".join(str(x) for x in entry) + " |")


def budgets(root, label):
    print(f"\n## {label}\n")
    print("All times are process medians in ms. The budget is half the corresponding "
          "Blood median. A check mark means the raw speedup reaches 2× before rounding.")
    head = ["Task", "Sink", "Control", "Trial", "Blood", "Budget", "Blood / trial", "2×"]
    def emit(title, cases):
        hits = sum(b >= 2*n for _,_,_,n,b in cases)
        faster = sum(b > n for _,_,_,n,b in cases)
        geo = st.geometric_mean(b/n for _,_,_,n,b in cases)
        print(f"\n### {title}\n\nFaster on {faster}/{len(cases)}, at least 2× on {hits}/{len(cases)}, "
              f"geometric mean {geo:.3f}×.")
        table(head, [(name,sink,*[f"{x/1e6:.3f}" for x in (o,n,b,b/2)], f"{b/n:.3f}×",
                      "✓" if b >= 2*n else "–") for name,sink,o,n,b in cases])
    proc = [(k, "pipe", *[med(v,"wall_ns",a) for a in ("before","after","blood")])
            for k,v in group(root / "plain/samples.csv").items()]
    emit("20-workload process harness", proc)
    def suite(which):
        return [json.loads(x) for x in (root / which / "samples.jsonl").read_text().splitlines()]
    regular = suite("plain/bbench")
    extra = suite("with-main")
    print("\nThe 12 bbench tasks overlap with the process harness. Control times come from the "
          "additional four-way run. The trial, Blood and budget use the original three-way run.")
    def tm(item, i):
        return st.median(item["results"][i]["wall_ns"])
    emit("12-task bbench suite",
         [(a["id"],a["output"],tm(b,3),tm(a,1),tm(a,0)) for a,b in zip(regular,extra)])
    print("\nThe simultaneous four-way bbench comparison serves as a cross-check.")
    emit("With control in the same bbench run",
         [(b["id"],b["output"],tm(b,3),tm(b,1),tm(b,0)) for b in extra])


def profiles():
    print("\n## Public search and verification cost\n")
    freeze = read(ROOT / "freeze.json")
    proofs = read(ROOT / "proofs.json")
    def ratios(name, t):
        by = group(ROOT / name / (t+".csv"))
        return st.geometric_mean(st.median(int(x["base_ns"])/int(x["candidate_ns"]) for x in data)
                                 for data in by.values())
    table(["Plan", "Control / grep", "Control / JSON", "Header proof s"],
          [(name, *[f"{ratios(name,t):.3f}×" for t in CONTROL], proofs[name]["seconds"]) for name in SEARCH])
    print(f'\nThe frozen pair uses {freeze["selected"]["cgrep"]} for grep and '
          f'{freeze["selected"]["cjq"]} for JSON. Full verification took {freeze["cost"]["seconds"]} s.')
    print("\nThe gap is the fastest verified median divided by the fastest test-passing "
          "median minus one, across the seven proposals on each public task. All passed "
          "the query contract. The combined pair alone repeated the entire project proof.")
    data = []
    pmu = []
    size = read(ROOT / "sizes.json")
    for t in CONTROL:
        winner = freeze["selected"][t]
        measured = {name: group(ROOT / name / (t+".csv")) for name in SEARCH}
        profile = {name: group(ROOT / name / (t+"-pmu.csv")) for name in ("control", winner)}
        for task in measured[winner]:
            times = {name:med(by[task],"candidate_ns") for name, by in measured.items()}
            best = min(times.values())
            verified = min(tm for name,tm in times.items() if proofs[name]["verified"])
            data.append((task,min(times,key=times.get),f"{best/1e6:.3f}",f"{verified/1e6:.3f}",
                         f"{verified/best-1:.2%}"))
            def metric(name, k):
                return med(profile[name][task],k)/1e6
            pmu.append((task, *[f"{metric(name,k):.2f}" for k in ("instructions","cycles")
                                for name in ("control",winner)],
                        f'{size[task]/med(profile[winner][task],"elapsed_ns"):.2f}'))
    table(["Task", "Fastest", "Tested ms", "Verified ms", "Gap"], data)
    print("\n## Separate diagnostics\n")
    bw = st.median(int(r["source_bytes"])/int(r["elapsed_ns"]) for r in rows(ROOT / "bandwidth.csv"))
    print(f"The independent 192 MiB read loop achieved a median {bw:.2f} GB/s. "
          "The query columns are millions of retired instructions and cycles, "
          "then input GB/s inside the instrumented CLI. These are diagnostic runs only.")
    table(["Task","M4 inst","Trial inst","M4 cycles","Trial cycles","Trial GB/s"], pmu)
    if not all((ROOT / (x+".csv")).exists() for x in ("workspace", "host")):
        return
    print("\n### Directory access on the public compiler tree\n")
    runs = [group(ROOT / (name+".csv"), "mode") for name in ("workspace", "host")]
    for r in runs:
        check(len(r)==12 and all(len(v)==12 for v in r.values()), "incomplete directory experiments")
    table(["Mode","Workspace ms","Host ms"],
          [(name,*[f'{med(r[name],"wall_ns")/1e6:.3f}' for r in runs]) for name in runs[0]])


def main():
    print("# Fresh Apple M4 results\n")
    print("Each tool was frozen once before the holdout seed was drawn. "
          "The speed vote is relative to the prior Apple tools. The 2× goal uses source-built Blood.")
    for tool, info in read(ROOT / "result.json")["result"].items():
        print(f'\n## {tool} {info["decision"]}\n\n' +
              '\n'.join("    "+s for s in ("Workload          Base ms Trial ms    Wall     CPU  Wins\n"+
                                           info["vote"].strip()).splitlines()))
    profiles()
    budgets(ROOT / "main-port", "Review main with Apple adapters")
    budgets(ROOT / "m4", "M4 incumbent")


if __name__ == "__main__":
    main()
