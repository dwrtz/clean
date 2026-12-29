"""Check that a project contains the winning source of a recorded experiment."""
import argparse
import hashlib
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from optimize import FLAGS, ROOT, check, decide, digest


def check_source(project, run):
    """Reconstruct the winner's input ledger using only the current checkout."""
    result = decide(run)
    check(run["result"] == result and result["decision"] == "PROMOTE",
          "no matching promotion decision")
    return check_snapshot(project, run, result["challenger"])


def check_snapshot(project, run, candidate):
    """Match one verified input set. Callers own the selection rule."""
    policy = json.loads(project.read_text())
    check(policy == run["policy"], "changed project policy")
    spec = policy["targets"][run["target"]]
    check(run["flags"] == FLAGS + spec["flags"], "changed flags")
    check(run["driver"] == digest(ROOT / "toolchain/optimize.py"), "changed decision driver")
    winner = run["attempts"][candidate]
    check(winner.get("tested") and winner.get("verified") and
          winner.get("receipt") and winner.get("proof_log"), "missing proof evidence")
    paths = [project.parent / p for p in policy["inputs"]]
    paths += [ROOT / "toolchain/simd" / name for name in ("bench.h", "Simd.lean")]
    current = {p.name: digest(p) for p in paths}
    check(len(paths) == len(current) and spec["header"] in current, "invalid source list")
    for alias, name in policy.get("aliases", {}).items():
        check(alias not in current, "invalid alias")
        current[alias] = current[name]
    for name, sha in current.items():
        check(winner["inputs"].get(name) == sha, "changed input: " + name)
    manifest = "".join(f"{current[n]}  {n}\n" for n in sorted(current, key=Path))
    sha = hashlib.sha256(manifest.encode()).hexdigest()
    current["inputs.sha256"] = sha
    check(winner["snapshot"] == current, "changed verification snapshot")
    recipe = (project.parent / policy["recipe"]).read_bytes()
    current["run.clean"] = hashlib.sha256(f"manifest {sha} inputs.sha256\n".encode() + recipe).hexdigest()
    check(winner["inputs"] == current, "changed verification recipe")
    return spec["header"], current[spec["header"]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("evidence", type=Path)
    args = parser.parse_args()
    path = args.evidence / "run.json"
    check((args.evidence / "run.sha256").read_text().split() == [digest(path), "run.json"],
          "changed run record")
    run = json.loads(path.read_text())
    check(json.loads((args.evidence / "freeze.json").read_text()) == run["frozen"],
          "changed freeze record")
    name, sha = check_source(args.project, run)
    print(f"Matched promoted {name} {sha}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError) as error:
        sys.exit(str(error))
