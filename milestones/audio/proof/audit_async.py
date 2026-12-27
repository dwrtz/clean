"""Check the standalone asynchronous stream model and audit the dependencies of every theorem."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

PROOF = Path(__file__).with_name("Async.lean")
LEAN = os.environ.get("LEAN", "lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "constants", "division", "nominal_period", "nominal_samples", "split", "range",
    "frame_steps", "newest", "in_place", "stencil", "window", "advance_time", "cumulative",
    "rebase", "pull_bounds", "wrap_distance", "wrapped_add", "mask", "distinct_slots",
    "occupancy", "publish", "reject", "no_overwrite", "release_slots", "flush", "prime",
    "concurrent_push", "concurrent_pull", "u32_distance", "u32_advance", "u32_mask",
    "u64_tick", "u64_parts", "clamp_bounds", "slew_bounds", "command_bounds",
    "worker_index", "span_size", "worker_window", "cut_gap", "rounded_fits", "packed_bound",
    "helper_capacity", "target_bound", "scratch_capacity", "ring_copies", "split_pull",
    "fill_units", "occupancy_feedback", "slew_formula", "snapshot_sample", "retain",
    "fifo_to_fir",
}


def lean(*args):
    try:
        result = subprocess.run([LEAN, *args], text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, check=True)
    except FileNotFoundError as exc:
        raise SystemExit("Lean 4.24.0 required. Set LEAN to its executable.") from exc
    except subprocess.CalledProcessError as exc:
        raise SystemExit(exc.stdout) from exc
    return result.stdout.strip()


def main():
    version = lean("--version")
    source = PROOF.read_bytes()
    names = re.findall(r"^theorem ([\w.]+)\b", source.decode(), re.MULTILINE)
    if REQUIRED - set(names):
        raise SystemExit(f"Missing theorems {sorted(REQUIRED - set(names))}")
    commands = "".join(f"#print axioms Async48.{name}\n" for name in names)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / PROOF.name
        path.write_bytes(source + b"\n" + commands.encode())
        output = lean("-j2", "-DwarningAsError=true", str(path))
    used = set()
    audited = []
    for line in output.splitlines():
        match = re.fullmatch(
            r"'Async48\.([\w.]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
            line)
        if not match:
            raise SystemExit(f"Unexpected Lean output {line!r}")
        audited.append(match[1])
        if match[2]:
            used.update(match[2].split(", "))
    if sorted(audited) != sorted(names) or used - ALLOWED:
        raise SystemExit(f"Missing audit or unexpected axiom {sorted(used - ALLOWED)}")
    print(json.dumps({
        "status": "pass",
        "lean": version,
        "model": PROOF.name,
        "sha256": hashlib.sha256(source).hexdigest(),
        "theorems": len(audited),
        "axioms": sorted(used),
        "checked": sorted(audited),
    }, indent=2))


if __name__ == "__main__":
    main()
