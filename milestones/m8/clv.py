#!/usr/bin/env python3
"""CLean M8. Lock reviewed contracts, elaborate checked programs and replay evidence."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from core import frontend, ir, emit

ROOT = Path(__file__).resolve().parent
TRUST = ROOT / "authority.json"
LEAN = os.environ.get("LEAN", "lean")
LEAN_FLAGS = ["-t0", "-DmaxHeartbeats=4800000", "-DmaxRecDepth=4096", "-DwarningAsError=true", "-Dlinter.unusedSimpArgs=false"]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
FILES = ["clv.py", "lean-toolchain", "core/__init__.py", "core/frontend.py", "core/ir.py",
         "core/emit.py", "core/owned.py", "core/Semantics.lean", "core/Heap.lean", "core/Multi.lean",
         "runtime/allocator.c"]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def encode(obj):
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode()


def require(test, message):
    if not test:
        raise ValueError(message)


def authority():
    return encode({"schema": 3, "files": {k: sha((ROOT / k).read_bytes()) for k in FILES},
                   "clang": frontend.FLAGS, "lean": LEAN_FLAGS, "axioms": sorted(ALLOWED)})


def frozen():
    expected = TRUST.read_bytes()
    require(expected == authority(), "verifier differs from authority.json")
    return sha(expected)


def read_project(d):
    files = {k: (d/k).read_bytes() for k in ["unit.c", "Spec.lean"]}
    if (d/"Proof.lean").exists():
        files["Proof.lean"] = (d/"Proof.lean").read_bytes()
    unit = frontend.extract(files["unit.c"])
    ir.validate(unit)
    return files, unit


def contract(files, unit):
    # Body, local variables and proofs can change without revising the contract.
    abi = [{k: f[k] for k in ("name", "contract", "params", "ret")} for f in unit["functions"]]
    return encode({"schema": unit["schema"], "record": unit["record"], "functions": abi,
                   "spec_sha256": sha(files["Spec.lean"])})


def sites(unit, raw):
    """Locations of semantic checks. Each Claim discharges its whole function."""
    checks = {"load": "index < length", "store": "index < length",
              "+": "sum ≤ UINT64_MAX", "-": "rhs ≤ lhs", "*": "product ≤ UINT64_MAX",
              "%": "divisor ≠ 0", "/": "divisor ≠ 0", "while": "finite evaluation",
              "return": "result and final state satisfy post"}
    if unit["schema"] >= 2:
        checks.update({"alloc": "positive representable word count, success and denial",
                       "copy": "live fresh destination, disjoint source (null allowed for zero), extents cover count",
                       "discard": "release one unconsumed live temporary, charge cancellation",
                       "borrow": "record current generation of non-dangling owner",
                       "move": "install fresh live block only in vacant slot, consume temporary",
                       "free": "release live generation exactly once or accept null",
                       "clear": "no live block may be discarded",
                       "load": "valid generation and index < length",
                       "store": "live writable region and index < length",
                       "null": "unconsumed allocation result", "nonnull": "unconsumed allocation result",
                       "return": "heap closed, invariant and post hold, destruction balanced"})
    def visit(n, path):
        if isinstance(n, list):
            for i, child in enumerate(n):
                yield from visit(child, f"{path}[{i}]")
        if isinstance(n, dict):
            if n.get("op") in checks:
                pos = n["at"]
                yield dict(path=path, op=n["op"], check=checks[n["op"]], byte=pos,
                           line=1 + raw.count(b"\n", 0, pos),
                           column=pos - raw.rfind(b"\n", 0, pos))
            for k, child in n.items():
                yield from visit(child, path + "." + k)
    result = {f["name"]: list(visit(f["body"], "body")) for f in unit["functions"]}
    return result


def run(cmd, tmp, timeout=120):
    env = {k: v for k, v in os.environ.items() if k not in
           {"CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "CCC_OVERRIDE_OPTIONS",
            "GCC_EXEC_PREFIX", "COMPILER_PATH", "LEAN_PATH", "LEAN_SRC_PATH"}}
    p = subprocess.run(cmd, cwd=tmp, env=env, capture_output=True, timeout=timeout)
    if p.returncode:
        raise ValueError((p.stdout+p.stderr).decode(errors="replace")[:8000] or
                         f"{cmd[0]} exited {p.returncode}")
    return p.stdout


def tools(tmp):
    cc = run([frontend.CLANG, "--version"], tmp).decode().splitlines()[0]
    lean = run([LEAN, "--version"], tmp).decode().strip()
    require(re.search(r"clang version 19[.]", cc), "expected Clang 19")
    require("version 4.24.0," in lean, "expected Lean 4.24.0")
    return {"clang": cc, "lean": lean, "target": frontend.FLAGS[0].split("=")[1],
            "flags": frontend.FLAGS, "lean_flags": LEAN_FLAGS}


def compile_unit(tmp, raw):
    (tmp/"unit.c").write_bytes(raw)
    cmd = [frontend.CLANG, *frontend.FLAGS]
    pp = run([*cmd, "-E", "-P", "unit.c"], tmp)
    run([*cmd, "-c", "unit.c", "-o", "unit.o"], tmp)
    return pp, (tmp/"unit.o").read_bytes()


def audit(unit, stdout):
    log = " ".join(stdout.decode().split())
    closures = {}
    names = ["Project." + prefix + f["name"] for f in unit["functions"]
             for prefix in ("checked_", "possible_")]
    if unit["schema"] >= 2:
        names.append("Project.lifetime")
        if unit["schema"] == 3:
            names.append("Project.accounted")
    for name in names:
        pattern = (re.escape("'" + name + "' ") +
                   r"(?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
        match = re.match(pattern, log)
        require(match, f"missing or unexpected Lean audit for {name}: {log[:500]}")
        axioms = set(match[1].split(", ")) if match[1] else set()
        require(axioms <= ALLOWED, f"{name} uses rejected axioms {axioms - ALLOWED}")
        closures[name] = sorted(axioms)
        log = log[match.end():].strip()
    require(not log, "unexpected output after Lean audit")
    return closures


def prove(tmp, files, unit):
    spec = files["Spec.lean"].decode()
    if unit["schema"] >= 2 and "Proof.lean" not in files:
        raise ValueError("owned profile requires a project proof")
    if "Proof.lean" in files:
        candidates = [("supplied", files["Proof.lean"].decode())]
    else:
        candidates = [("simplify", emit.automatic(unit, False)),
                      ("split-and-omega", emit.automatic(unit, True))]
    attempts = []
    for i, (strategy, proof) in enumerate(candidates):
        code = emit.generate(unit, spec, proof).encode()
        (tmp/"Checked.lean").write_bytes(code)
        attempt = {"strategy": strategy, "proof": sha(proof.encode())}
        attempts.append(attempt)
        try:
            stdout = run([LEAN, *LEAN_FLAGS, "Checked.lean"], tmp)
        except ValueError as err:
            if i+1 == len(candidates) or "unsolved goals" not in str(err):
                raise
            attempt.update(status="rejected", diagnostic=str(err)[:1600])
            continue
        closures = audit(unit, stdout)
        attempt["status"] = "accepted"
        return code, attempts, closures
    raise ValueError("proof attempts exhausted")


def verify(d, pinned):
    files, unit = read_project(d)
    lock = (d/"contract.lock").read_bytes()
    require(contract(files, unit) == lock, "contract, labels or ABI changed")
    raw = files["unit.c"]
    erased = re.sub(rb"/\*@ contract [A-Za-z0-9_.]+; @\*/", b"", raw)
    with tempfile.TemporaryDirectory() as path:
        tmp = Path(path)
        versions = tools(tmp)
        pp, obj = compile_unit(tmp, raw)
        pp2, obj2 = compile_unit(tmp, erased)
        require(pp == pp2 and obj == obj2, "erasing contracts changed compilation")
        runtime = {}
        if unit["schema"] >= 2:
            (tmp/"allocator.c").write_bytes((ROOT/"runtime/allocator.c").read_bytes())
            run([frontend.CLANG, frontend.FLAGS[0], "-std=c17", "-O3", "-fno-lto",
                 "-Wall", "-Wextra", "-Werror", "-c", "allocator.c", "-o", "allocator.o"], tmp)
            runtime["allocator.o"] = (tmp/"allocator.o").read_bytes()
        code, attempts, closures = prove(tmp, files, unit)
    require(read_project(d) == (files, unit) and (d/"contract.lock").read_bytes() == lock,
            "project changed during verification")
    require(frozen() == pinned, "verifier changed during verification")
    bundle = {"ir.json": encode(unit), "obligations.json": encode(sites(unit, raw)),
              "Checked.lean": code, "unit.o": obj, **runtime}
    if unit["schema"] == 3:
        bundle["regions.json"] = encode({f["name"]: {
            "slots":ir.bindings(f),
            "permit_order":[d["name"] for d in f["ptrs"] if d["type"]=="fresh"]}
            for f in unit["functions"]})
    report = dict(schema=unit["schema"], verifier=pinned, contract=sha(lock), toolchain=versions,
                  inputs={k: sha(v) for k, v in files.items()},
                  artifacts={k: sha(v) for k, v in bundle.items()},
                  preprocessed=sha(pp), annotations_erased_object=sha(obj2),
                  attempts=attempts, axioms=closures, functions=len(unit["functions"]))
    bundle["receipt.json"] = encode(report)
    return bundle


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("freeze")
    for kind in ["lock", "emit", "verify", "replay"]:
        p = sub.add_parser(kind)
        p.add_argument("project", type=Path)
        if kind in {"verify", "replay"}:
            p.add_argument("--out", type=Path, required=kind == "replay")
    args = parser.parse_args()
    if args.cmd == "freeze":
        with TRUST.open("xb") as f:
            f.write(authority())
        print("Frozen verifier", frozen())
        return
    d = args.project
    if args.cmd in {"emit", "lock"}:
        files, unit = read_project(d)
        if args.cmd == "emit":
            print(emit.generate(unit, files["Spec.lean"].decode(),
                                files.get("Proof.lean", b"").decode(), audit=False), end="")
        else:
            with (d/"contract.lock").open("xb") as f:
                f.write(contract(files, unit))
            print("Locked", d/"contract.lock")
        return
    pinned = frozen()
    bundle = verify(d, pinned)
    if args.cmd == "replay":
        require(set(x.name for x in args.out.iterdir()) == set(bundle), "bundle inventory mismatch")
        for name, data in bundle.items():
            require((args.out/name).read_bytes() == data, "replay mismatch in " + name)
    elif args.out:
        args.out.mkdir(parents=True, exist_ok=False)
        for name, data in bundle.items():
            (args.out/name).write_bytes(data)
    r = json.loads(bundle["receipt.json"])
    print(f"{args.cmd} OK | {d} | {r['functions']} functions | "
          f"{len(r['axioms'])} audited declarations | {len(r['attempts'])} attempt(s) | "
          f"object {r['artifacts']['unit.o'][:16]}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.TimeoutExpired, RecursionError) as e:
        sys.exit("REJECTED " + str(e))
