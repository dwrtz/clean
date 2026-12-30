"""Build a fresh public CLean project. Python never decides equivalence."""
import hashlib
import json
import os
import re
import subprocess
import time
from pathlib import Path
from ir import check, render

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = ["ScanIR.lean", "Schedule.lean", "Rewrite.lean", "ScanC.lean"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True)+"\n")


def seq(args):
    return "["+", ".join(args)+"]"


def term(node):
    if isinstance(node, int):
        return str(node)
    op, *args = node
    name = "." + op if op in ("load","lit","pick","delay") else ".bin ." + op
    return "(" + name + " " + " ".join(map(term,args)) + ")"


def program(stages):
    def block(b):
        guard = "none" if b.guard is None else f"some {b.guard}"
        sinks = seq(f"(.{k}, {r})" for k,r in b.sinks)
        return "⟨" + ", ".join([str(b.vector).lower(), seq(map(term,b.code)), sinks, guard]) + "⟩"
    return seq(map(block, stages))


def witness(a, b, edits):
    def rule(e):
        op, *args = e
        args = ["."+t if isinstance(t, str) else term(t) for t in args]
        return f".{op} " + " ".join(args)
    return f"""import ScanLibrary
open CLean.Scan
def beforeScan : Program := {program(a)}
def afterScan : Program := {program(b)}
def steps : List Edit := {seq(map(rule,edits))}

#eval show IO Unit from do
  if let some (step, byte) := counterexample steps then
    IO.println ("refuted edit " ++ toString step ++ " at byte " ++ toString byte)

theorem accepted : Contract requested inputC outputC := by
  apply certify requested inputC outputC beforeScan afterScan steps
  · first | decide +kernel | fail "input C round trip"
  · first | decide +kernel | fail "candidate C round trip"
  · first | decide +kernel | fail "invalid reference loads or registers"
  · first | decide +kernel | fail "invalid candidate loads, registers or skipped state"
  · first | decide +kernel | fail "scalar input differs from independent goal"
  · first | decide +kernel | fail "unjustified expression rewrite"
  · first | decide +kernel | fail "candidate sinks or order differ from certified edits"
"""


def library():
    # One module and one audit cover the generic proofs, independent task
    # and captured headers. The separate proposal module can only import it.
    code = ["import Init\n"]
    for f in MODULES:
        data = (HERE / f).read_text()
        check(data.startswith("import "), f"unexpected imports in {f}")
        code.append(data.split("\n",1)[1])
    return "".join(code)


def recipe(src):
    manifest = src / "inputs.sha256"
    names = sorted(p.name for p in src.iterdir() if p.name not in ("inputs.sha256","run.clean"))
    manifest.write_text("".join(f"{digest(src / n)}  {n}\n" for n in names))
    pins = "".join(f"pin {digest(src / f)} {f}\n" for f in ("Library.lean","Goal.lean","scalar.h"))
    (src / "run.clean").write_text(f"""manifest {digest(manifest)} inputs.sha256
{pins}
module ScanLibrary.lean
append Library.lean
append Goal.lean
source inputC scalar.h
source outputC kernel.h
require CLean.Scan loads ssaSize laneExact carryNext reductionBound foldBound vectorize safeValue schedule restructure noLostCarry skipBlock blockExact sharing pointwise pushdown factor preserve sound certify
audit

module Proposal.lean
append Proposal.lean
oblige accepted CLean.Scan.Contract requested inputC outputC
audit
""")


def prepare(root, owner, a, b, edits, reach):
    src = root / "input"
    src.mkdir(parents=True)
    for name, content in owner.items():
        (src / name).write_bytes(content)
    (src / "kernel.h").write_text(render(reach,b))
    (src / "Proposal.lean").write_text(witness(a,b,edits))
    recipe(src)
    return src


def verify(root, deadline):
    log = root / "proof.log"
    start = time.monotonic()
    tool = Path(os.getenv("CLEAN", ROOT/"build/clean")).resolve()
    check(not (root / "proof").exists(), "reused verifier directory")
    with log.open("x") as f:
        result = subprocess.run([tool, "verify", "input/run.clean", "proof"], cwd=root,
                                stdout=f, stderr=subprocess.STDOUT, timeout=deadline-start)
    out = root / "proof"
    msg = log.read_text().replace(str(root) + "/", "")
    msg = msg.replace(os.environ.get("LEAN", "lean"), "lean")
    log.write_text(msg)
    ok = result.returncode == 0
    check((out / "verified").exists() == ok and not (out / ".verified").exists(), "receipt mismatch")
    if ok:
        check((out / "verified").read_text().strip() == "2 checked units and modules", "wrong receipt")
        check({f.name:digest(f) for f in (root/"input").iterdir() if f.name != "run.clean"} ==
              {f.name:digest(f) for f in (out/"source").iterdir()}, "different captured source")
    bad = re.search(r"refuted edit (\d+) at byte (\d+)",msg)
    return dict(ok=ok, seconds=round(time.monotonic()-start,4), log=digest(log),
                counter=list(map(int,bad.groups())) if bad else None)
