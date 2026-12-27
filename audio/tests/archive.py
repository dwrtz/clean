"""Consistency checks for the recorded benchmarks, quality and Lean audit."""
from pathlib import Path
import csv
import hashlib
import json
import math

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def main():
    with (RESULTS / "proof.json").open() as f:
        proof = json.load(f)
    require(proof["status"] == "pass" and proof["theorems"] == len(proof["checked"])
            and "arbitrary_calls" in proof["checked"], "proof status")
    require(proof["sha256"] == hashlib.sha256((ROOT / "proof/Stream.lean").read_bytes()).hexdigest(),
            "proof hash")
    with (RESULTS / "quality.json").open() as f:
        signal = json.load(f)
    with (ROOT / "design/filter_metrics.json").open() as f:
        design = json.load(f)
    require(hashlib.sha256((ROOT / "src/coeffs.h").read_bytes()).hexdigest() == design["header_sha256"],
            "coefficient hash")
    for q in ("fast", "hifi", "linear"):
        require(signal[q]["impulse"]["phase_tap_pairs"] == signal[q]["taps"]*147, q)
        require(signal[q]["taps"] == design["profiles"][q]["taps_per_phase"], q)
    group = {}
    for mode, n in (("burst", 111), ("paced", 7), ("dedicated", 7), ("lanes", 18)):
        with (RESULTS / (mode + ".csv")).open() as f:
            data = list(csv.DictReader(f))
        require(len(data) == n, mode)
        for d in data:
            name = f"{mode} {d['channels']}x{d['frames']} {d['threads']}t"
            ch, frames, calls = (int(d[k]) for k in ("channels", "frames", "calls"))
            count = (frames*calls*147+159)//160
            rate = count*ch*float(d["wall_x_realtime"])*48000/(frames*calls*1e6)
            require(abs(rate-float(d["wall_Msamples_s"])) < .0013, name+" rate")
            key = (mode == "lanes", ch, frames, calls, d["quality"], d["kernel"], d.get("layout"))
            check = float(d["checksum"])
            require(math.isclose(check, group.setdefault(key, check), abs_tol=1e-5), name+" checksum")
            if mode == "lanes":
                continue
            require(mode == d["mode"] and signal[d["quality"]]["taps"] == int(d["taps"]), name)
            require(int(d["p50_ns"]) <= int(d["p99_ns"]) <= int(d["p999_ns"]) <= int(d["max_ns"]), name)
            require(int(d["compute_overruns"]) <= int(d["deadline_misses"]) <= calls, name)
            require(int(d["release_to_done_max_ns"]) >= int(d["max_ns"]), name)
            require(int(d["dispatched"]) == int(d["used"]) + int(d["recomputed"]), name)
            require(int(d["used"]) <= int(d["used_samples"]) <= int(d["offered_samples"]) <= count*ch, name)
            if d["threads"] == "1":
                require(int(d["dispatched"]) == int(d["busy"]) == 0, name)
        print(f"Verified {n} {mode} records")


if __name__ == "__main__":
    main()
