"""Check asynchronous release artifacts against the freshly run model."""
from pathlib import Path
import csv
import hashlib
import json
import math

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"


def rows(path):
    with path.open(newline="") as f:
        return list(csv.DictReader(f))


def require(ok, label):
    if not ok:
        raise ValueError(label)


def main():
    audited = json.loads((RESULTS / "proof_async.json").read_text())
    digest = hashlib.sha256((ROOT / "proof" / "Async.lean").read_bytes()).hexdigest()
    require(audited["sha256"] == digest and audited["status"] == "pass" and
            "fifo_to_fir" in audited["checked"], "ASRC proof identity")
    checksums = {}
    speed = rows(RESULTS / "async_bench.csv")
    require(len(speed) == 30, "benchmark rows")
    for r in speed:
        key = (r["quality"], r["channels"], r["frames"])
        require(r["checksum"] == checksums.setdefault(key, r["checksum"]), key)
        require(not int(r["xruns"]) and int(r["fractional_calls"]) >= int(r["calls"])*.99, key)
        require(int(r["dispatched"]) == int(r["used"]) + int(r["recomputed"]), key)
        require(int(r["used_samples"]) <= int(r["offered_samples"]), key)
        require(int(r["p50_ns"]) <= int(r["p99_ns"]) <= int(r["max_ns"]), key)
        require(math.isclose(float(r["wall_Msamples_s"]),
                             float(r["wall_x_realtime"])*.0441*int(r["channels"]),
                             abs_tol=.0013), key)
    # The new run may use a different instruction set, so allow small
    # numerical variation in tone phase error and floating-point fields.
    for file in ["clock_summary.csv", "replay.csv", "replay_1024.csv"]:
        a = rows(RESULTS / file)
        b = rows(ROOT / "build" / file)
        require(len(a)==len(b) and a, file)
        for x,y in zip(a,b,strict=True):
            for k in x:
                if k=="case":
                    require(x[k]==y[k], file)
                elif k!="bytes":
                    tol=.2 if k=="max_phase_time_error_us" else .00015
                    require(abs(float(x[k])-float(y[k]))<tol, (file,k,x[k],y[k]))
    print("PASS ASRC audit identity, throughput checksums, dual-clock outcomes and both recorded replays")


if __name__ == "__main__":
    main()
