"""Check the standalone stream model and audit the dependencies of every theorem."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

PROOF = Path(__file__).with_name("Stream.lean")
LEAN = os.environ.get("LEAN", "lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "accepts", "endpoints", "block_period", "split_count", "split_index",
    "in_place", "scratch_bounds", "simd_bounds", "local_bounds", "predict",
    "owner_exists", "owner_unique", "cut_bounds", "split_span", "slice_window",
    "interleaved", "initial_correct", "Correct.rebase", "Correct.causal",
    "worker_span", "Correct.step", "Correct.run", "streaming",
    "assigned_unique", "assigned_exists", "span_size", "packed_bound",
    "helper_capacity", "Correct.render", "arbitrary_calls",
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
    commands = "".join(f"#print axioms Audio48.{name}\n" for name in names)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / PROOF.name
        path.write_bytes(source + b"\n" + commands.encode())
        output = lean("-j2", "-DwarningAsError=true", str(path))
    used = set()
    audited = []
    for line in output.splitlines():
        match = re.fullmatch(
            r"'Audio48\.([\w.]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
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
