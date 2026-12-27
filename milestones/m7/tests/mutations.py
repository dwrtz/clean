"""End-to-end M7 acceptance and rejection controls on disposable copies.

The Lean negative cases show that the existing proof fails for the changed C.
They do not establish that no alternative proof could be constructed.
"""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "clv.py"
STACK = ROOT / "projects/stack"
LOCK = "contract, labels or ABI changed"
AUTHORITY = "verifier differs from authority.json"


def invoke(action, project, out, reasons=(), cli=CLI):
    proc = subprocess.run([sys.executable, "-B", str(cli), action, str(project),
                           "--out", str(out)], capture_output=True, text=True, timeout=150)
    if reasons:
        if (proc.returncode != 1 or not proc.stderr.startswith("REJECTED ") or proc.stdout
                or not all(reason in proc.stderr for reason in reasons)
                or (action == "verify" and out.exists())):
            raise RuntimeError(f"{project.name}: expected rejection {reasons}, got {proc}")
    elif proc.returncode or not proc.stdout.startswith(action + " OK"):
        raise RuntimeError(f"failed positive control: {proc}")


def edit(path, old, new, count=1):
    text = path.read_text()
    if text.count(old) != count or new == old:
        raise ValueError(f"{path.name}: expected {count} replacement(s) of {old!r}")
    path.chmod(0o600)
    path.write_text(text.replace(old, new))


def main(tmp):
    accepted, rejected = [], []
    base = shutil.copytree(STACK, tmp/"base")
    bundle = tmp/"base.out"
    invoke("verify", base, bundle)
    accepted.append("unchanged")
    formatted = shutil.copytree(base, tmp/"format")
    edit(formatted/"unit.c", "s->data[s->len] = x;", "s->data [ s->len ]  =  x ;")
    invoke("verify", formatted, tmp/"format.out")
    for artifact in ("unit.o", "allocator.o", "Checked.lean"):
        if (tmp/"format.out"/artifact).read_bytes() != (bundle/artifact).read_bytes():
            raise RuntimeError(f"formatting changed {artifact}")
    accepted.append("format_same_lock")
    invoke("replay", base, bundle)
    accepted.append("replay")

    def reject(label, d, *reasons, replay=None, cli=CLI):
        invoke("verify" if replay is None else "replay", d,
               replay or tmp/(label+".out"), reasons, cli)
        rejected.append(label)

    def mutant(label, old, new, *reasons, name="unit.c", count=1):
        d = shutil.copytree(base, tmp/label)
        edit(d/name, old, new, count)
        reject(label, d, *reasons)

    # Same ABI, labels, specification, proof and contract.lock. These inputs
    # must reach Lean checking. The mutant objects are never executed.
    lean = ("Checked.lean:", "error")
    mutant("growth_missing_release", "        cl_free(s->data);\n", "", *lean)
    mutant("destroy_missing_release", "    cl_free(s->data);\n    s->data = 0;",
           "    s->data = 0;", *lean)
    mutant("double_release", "        cl_free(s->data);",
           "        cl_free(s->data);\n        cl_free(s->data);", *lean)
    mutant("stale_after_install", "        cl_free(s->data);\n        s->data = p;",
           "        size_t *old = s->data;\n        cl_free(s->data);\n"
           "        s->data = p;\n        if (s->len != 0) x = old[0];", *lean)
    mutant("incorrect_index", "s->data[s->len] = x;", "s->data[s->len + 1] = x;", *lean)
    mutant("ignored_denial", "        if (p == 0)\n            return false;\n", "", *lean)

    # Distinguish a stale review lock from a failed proof or parser rejection.
    mutant("changed_abi", "Stack *s, size_t x", "size_t x, Stack *s", LOCK)
    mutant("changed_spec", "s.f_len ≤ s.f_cap", "s.f_len < s.f_cap", LOCK, name="Spec.lean")
    mutant("changed_destroy_label", "Stack.destroy;", "Stack.release;", LOCK)
    mutant("changed_release_identifier", "cl_free", "cl_drop", "expected /*@ contract",
           count=3)
    mutant("tampered_lock", '"schema": 2', '"schema": 1', LOCK, name="contract.lock")
    mutant("forbidden_placeholder", "theorem proved : Claim := by",
           "theorem proved : Claim := by sorry", "unsupported Lean directive or token sorry",
           name="Proof.lean", count=3)

    # Keep the original pinned manifest and the CLI byte-for-byte identical.
    # Each case changes one file in a new copy.
    for label, component, old, new in [
        ("modified_runtime", "runtime/allocator.c", "free(p);", "(void)p;"),
        ("modified_verifier", "core/Heap.lean", "end Heap", "end Heap\n"),
    ]:
        d = tmp/label
        for folder in ("core", "runtime"):
            shutil.copytree(ROOT/folder, d/folder)
        for file in ("authority.json", "clv.py", "lean-toolchain"):
            shutil.copy2(ROOT/file, d/file)
        edit(d/component, old, new)
        reject(label, base, AUTHORITY, replay=bundle, cli=d/"clv.py")

    altered = shutil.copytree(bundle, tmp/"tampered.out")
    edit(altered/"receipt.json", '"functions": 3', '"functions": 2')
    reject("tampered_receipt", base, "replay mismatch in receipt.json", replay=altered)
    return dict(status="pass", accepted=accepted, rejected=rejected)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(main(Path(scratch)), separators=(",", ":")))
