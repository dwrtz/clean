"""Audit live evidence, archive raw observations and rebuild only the reviewed vote."""
import contextlib
import gzip
import hashlib
import io
import json
import re
import shutil
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
import bench
import compiler as cc
import holdout
import vote
from compiler import HERE, BLOOD, BUILD, CONTROL, SEARCH, check, digest, read, save, run

RESULTS = HERE / "results"
PIN = HERE / "approved.sha256"
ARCHIVE = ["plain/host.txt", "plain/samples.csv", "plain/manifest.sha256",
           "plain/bbench/binaries.sha256", "plain/bbench/samples.jsonl",
           "results/with-main/samples.jsonl", "results/with-main/binaries.sha256"]


def audit(job):
    frozen = vote.audit(job)
    result = read(job / "result.json")
    check(result["freeze"] == digest(job / "freeze.json"), "changed freeze")
    root = job / "final"
    check(result["data"] == bench.paths(root, result["data"]), "changed holdout")
    for t in CONTROL:
        with contextlib.redirect_stdout(io.StringIO()):
            v = vote.decision(job, root / (t+".csv"), frozen["selected"][t])
        check(v == result["result"][t], "vote mismatch")


def ledger(out):
    return "".join(f"{digest(p)}  {p.relative_to(out)}\n" for p in sorted(out.rglob("*"))
                   if p.is_file() and p != out / "manifest.sha256")


def pack(job, out):
    audit(job)
    frozen = read(job / "freeze.json")
    snap = frozen["snapshot"]
    out.mkdir()
    files = ["freeze.json", "result.json", *snap["search"]]
    files += ["final/" + n for n in snap["proof"]]
    files += ["final/src/" + n for n in ("QueryG.h", "QueryJ.h", "QueryAgent.lean")]
    files += ["final/" + t + ".csv" for t in CONTROL]
    for name in ["control", *SEARCH]:
        for t in CONTROL:
            files.extend([name + "/" + t + ext for ext in (".s.gz", "-pmu.csv")])
    for p in set(files) - {"duel"}:
        (out / p).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(job / p, out / p)
    for prior in ("main-port", "m4"):
        for item in ARCHIVE:
            dest = out / prior / item.replace("results/", "")
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(job / prior / "build" / item, dest)
    save(out / "sizes.json", {k:(BUILD / path).stat().st_size for k,path in bench.PUBLIC.items()})
    for name in ("workspace.csv", "host.csv", "preflight.txt", "diagnostic.json"):
        if (job.parent / name).exists():
            shutil.copyfile(job.parent / name, out / name)
    # Optional development pilot. Never used by choose or by the vote.
    pilot = job.parent / "search"
    if pilot != job and (job.parent / "first.in").is_file():
        for name in ("ends", "inner", "wide", "single", "packed", "control"):
            for path in (pilot / name).glob("*.csv"):
                (out / "pilot" / name).mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, out / "pilot" / name / path.name)
        for file in ("first.in", "search/search.json"):
            shutil.copyfile(job.parent / file, out / "pilot" / Path(file).name)
    (out / "manifest.sha256").write_text(ledger(out))
    print("Review digest", digest(out / "manifest.sha256"))


def hashes(path):
    return {line[66:]: line[:64] for line in path.read_text().splitlines() if line[64:66] == "  "}


def preflight(path):
    """Ignore the cumulative top reading. Each phase ends at its first quiet sample pair."""
    lines = iter(path.read_text().splitlines())
    for label in ("IO-workspace", "IO-host", "Prototype", "SearchRetry", "FinalSearch",
                  "Confirmation", "Blood main-port", "Blood m4"):
        for attempt in range(1, 5):
            check(next(lines, "") == f"{label} preflight {attempt}", "wrong load sequence")
            idle = []
            for _ in range(3):
                match = re.fullmatch(r"CPU usage: [0-9.]+% user, [0-9.]+% sys, ([0-9.]+)% idle",
                                     next(lines, ""))
                check(match and 0 <= float(match[1]) <= 100, "bad idle reading")
                idle.append(float(match[1]))
            if min(idle[1:]) >= 85:
                break
        else:
            raise ValueError("insufficient idle CPU for " + label)
    check(next(lines, None) is None, "extra preflight")


def diagnostics(out):
    if (out / "preflight.txt").exists():
        preflight(out / "preflight.txt")
    modes = ["walk", "open", "read", "bulk-walk", "bulk-open", "bulk-read",
             "bulk-sized", "pread", "path", "map-touch", "m4", "blood"]
    for name in ("workspace", "host"):
        path = out / (name + ".csv")
        if not path.exists():
            continue
        samples = vote.rows(path)
        check(len(samples) == 144, "incomplete filesystem samples")
        sizes = {}
        for n, row in enumerate(samples):
            r, pos = divmod(n, 12)
            slot = (r + ((pos+1)//2 if pos%2 else -(pos//2))) % 12
            check((int(row["round"]), int(row["position"]), row["mode"]) == (r,pos,modes[slot]),
                  "wrong filesystem mode or order")
            size = int(row["stdout_bytes"])
            check(min(int(row["wall_ns"]), int(row["cpu_us"]), size) > 0 and
                  size == sizes.setdefault(slot >= 10, size), "invalid filesystem sample")
    bw = vote.rows(out / "bandwidth.csv")
    check(len(bw) == 12 and all(int(r["round"]) == i and int(r["source_bytes"]) == 192 << 20 and
          int(r["elapsed_ns"]) > 0 for i,r in enumerate(bw)), "invalid bandwidth samples")
    for name in ["control", *SEARCH]:
        for t in CONTROL:
            samples = vote.rows(out / name / (t + "-pmu.csv"))
            workloads = list(vote.score(out / "ends" / (t + ".csv")))
            check(len(samples) == 20, "missing counter samples")
            for i, row in enumerate(samples):
                check((row["workload"], int(row["round"])) == (workloads[i//5], i%5) and
                      all(int(row[k]) > 0 for k in ("cycles", "instructions", "elapsed_ns")),
                      "invalid counter sample")


def checked_suites(out, snap):
    for prior in ("main-port", "m4"):
        sub = out / prior
        run(BLOOD, "sh", "lab/threshold.sh", sub / "plain", capture_output=True)
        host = hashes(sub / "plain/host.txt")
        base = hashes(sub / "plain/bbench/binaries.sha256")
        extra = hashes(sub / "with-main/binaries.sha256")
        for tool, sha in snap["binaries"].items():
            check(host[tool] == sha, "different challenger")
        if prior == "m4":
            check(all(host["before/"+t] == sha for t,sha in snap["inputs"]["controls"].items()),
                  "wrong M4 control")
        check(extra == {**base, **{p: host[p] for p in ("before/cgrep", "before/cjq")}},
              "changed with-main binaries")
        def samples(which):
            return [json.loads(line) for line in (sub / which / "samples.jsonl").read_text().splitlines()]
        primary = samples("plain/bbench")
        secondary = samples("with-main")
        check(len(primary) == len(secondary) == 12, "bad bbench sample count")
        for a,b in zip(primary, secondary):
            check(all(a[k] == b[k] for k in ("id", "output", "parity", "version", "config")), "wrong suite")
            cmds = [r["command"] for r in a["results"]]
            check([r["command"] for r in b["results"]] == cmds + [cmds[1].replace("../c", "../before/c",1)],
                  "wrong command")
            check(sorted(i for r in b["results"] for i in r["seq"]) == list(range(40)), "bad order")
            check(all(len(r["wall_ns"]) == 10 and min(r["wall_ns"]) > 0 for r in b["results"]),
                  "bad timings")


def replay(out, approved=True):
    if approved:
        check(digest(out / "manifest.sha256") == PIN.read_text().strip(), "unreviewed archive")
    check(ledger(out) == (out / "manifest.sha256").read_text(), "incomplete or changed archive")
    diagnostics(out)
    frozen = read(out / "freeze.json")
    snap = frozen["snapshot"]
    data = read(out / "search.json")
    result = read(out / "result.json")
    proof = read(out / "proofs.json")
    check(digest(out / "freeze.json") == result["freeze"], "wrong decision inputs")
    check(snap["inputs"]["sources"] == bench.paths(HERE, data["sources"]), "source change")
    check(snap["inputs"]["scripts"] == bench.paths(BLOOD, data["scripts"]), "sampler change")
    check(snap["rules"] == bench.paths(HERE, ["vote.py", "holdout.py"]), "vote change")
    check(snap["tests"] == bench.paths(BLOOD, vote.TESTS), "test change")
    check(all(data[k] == v for k,v in snap["inputs"].items()), "wrong search")
    for p, h in snap["search"].items():
        check(h == (data["programs"][p] if p == "duel" else digest(out / p)), "search evidence mismatch")
    root = out / "final"
    check(bench.paths(root, snap["proof"]) == snap["proof"], "wrong proof")
    check((root / "build/verified/verified").read_text().strip() == "26 checked units and modules",
          "missing full receipt")
    check(frozen["cost"]["verified"] and frozen["cost"]["log"] == digest(root / "proof.txt"),
          "unsuccessful build")
    picks = vote.choose(out, proof)
    check(picks == frozen["selected"], "different finalist")
    params = cc.plan(*[picks[t] for t in CONTROL])
    spec = root / "src"
    check(digest(spec / "inputs.sha256") == frozen["source"] and
          digest(spec / "run.clean") == frozen["recipe"], "wrong build recipe")
    source = hashes(spec / "inputs.sha256")
    for template, name in cc.ENGINE.items():
        check((spec / name).read_text() == cc.render(template, params) and
              digest(spec / name) == source[name], "wrong header")
    check((spec / "QueryAgent.lean").read_text() == cc.witness(params), "wrong witness")
    for name in ("QuerySpec.lean", "QuerySource.lean", "QueryProof.lean"):
        check(digest(HERE / name) == source[name], "stale proof module")
    # Never execute a binary from an evidence directory. Rebuild the
    # arithmetic judge with the same policy, then replay every individual pair.
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        run(tmp, "clang", *bench.FLAGS, "-DREPLAY", HERE / "duel.c", "-o", "duel")
        for name in SEARCH:
            sub = out / name
            check(read(sub / "plan.json") == cc.plan(name, name), "different program")
            check(proof[name]["verified"] and digest(sub / "check/proof.txt") == proof[name]["log"],
                  "unproved candidate")
            with contextlib.redirect_stdout(io.StringIO()):
                for t in CONTROL:
                    bench.judge(tmp, sub / (t+".csv"), False)
        for t in CONTROL:
            check(data["cases"][picks[t]][t]["binary"] == snap["binaries"][t], "different executable")
            for name in ["control", *SEARCH]:
                asm = gzip.decompress((out / name / (t+".s.gz")).read_bytes())
                check(hashlib.sha256(asm).hexdigest() == data["cases"][name][t]["disassembly"],
                      "wrong disassembly")
            # decision reads only the timing CSV and the selected public score.
            (tmp / picks[t]).mkdir(exist_ok=True)
            shutil.copyfile(out / picks[t] / (t+".csv"), tmp / picks[t] / (t+".csv"))
            check(vote.decision(tmp, root / (t+".csv"), picks[t]) == result["result"][t], "wrong vote")
        holdout.generate(tmp, result["seed"])
        check(bench.paths(tmp, result["data"]) == result["data"], "different holdout")
    checked_suites(out, snap)
    return result


if __name__ == "__main__":
    if sys.argv[1:] == ["replay"]:
        replay(RESULTS)
    elif len(sys.argv) == 3 and sys.argv[1] == "audit":
        audit(Path(sys.argv[2]).resolve())
    elif len(sys.argv) == 4 and sys.argv[1] == "pack":
        pack(Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve())
    else:
        sys.exit("usage: review.py replay | audit JOB | pack JOB OUT")
