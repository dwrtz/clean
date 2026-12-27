"""M9 CLI controls on isolated copies of the table and two-owner fixture.

A changed program failing the archived proof is a regression check. This
does not establish that a different proof is impossible. No mutant runs.
"""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "clv.py"
LOCK = "contract, labels or ABI changed"
AUTHORITY = "verifier differs from authority.json"
LEAN = ("Checked.lean:", "error")


def invoke(action, project, out, reasons=(), cli=CLI):
    proc = subprocess.run([sys.executable, "-B", str(cli), action, str(project),
                           "--out", str(out)], capture_output=True, text=True, timeout=150)
    if reasons:
        if (proc.returncode != 1 or not proc.stderr.startswith("REJECTED ") or proc.stdout
                or not all(reason in proc.stderr for reason in reasons)
                or any(msg in proc.stderr.lower() for msg in (
                    "timeout", "maximum recursion depth", "maximum number of heartbeats",
                    "stack overflow", "out of memory"))
                or (action == "verify" and out.exists())):
            raise RuntimeError(f"{project}: expected rejection {reasons}, got {proc}")
    elif proc.returncode or not proc.stdout.startswith(action + " OK"):
        raise RuntimeError(f"positive control failed: {proc}")


def edit(path, old, new, count=1):
    source = path.read_text()
    if source.count(old) != count or new == old:
        raise ValueError(f"{path.name}: expected {count} replacement(s) of {old!r}")
    path.chmod(0o600)
    path.write_text(source.replace(old, new))


def main(tmp):
    sources, bundles = {}, {}
    for name, path in (("pair", "fixtures/pair"), ("table", "projects/table")):
        sources[name] = shutil.copytree(ROOT/path, tmp/name)
        bundles[name] = shutil.copytree(ROOT/"evidence"/name, tmp/(name+".out"))

    # Use the original CLI and frozen evidence, including the actual generated
    # Lean program, object, runtime and inferred pointer bindings.
    def replay(name):
        invoke("replay", sources[name], bundles[name])

    def reformat():
        d = shutil.copytree(sources["table"], tmp/"format")
        edit(d/"unit.c", "q[h] = t->values[j];", "q [ h ]  = t->values [ j ] ;")
        out = tmp/"format.out"
        invoke("verify", d, out)
        for file in ("unit.o", "allocator.o", "Checked.lean", "regions.json"):
            if (out/file).read_bytes() != (bundles["table"]/file).read_bytes():
                raise RuntimeError(f"formatting changed {file}")

    # Each job has unique paths. Reporting follows submission order.
    rejected = []

    def mutant(name, label, old, new, reasons=LEAN, file="unit.c", count=1):
        d = shutil.copytree(sources[name], tmp/label)
        edit(d/file, old, new, count)
        rejected.append((label, ("verify", d, tmp/(label+".out"), reasons)))

    # Changed C semantics, unchanged contract and proof. These cases require
    # a Lean error, with timeouts and resource failures excluded above.
    mutant("table", "missing_discard", "            cl_free(p);\n", "")
    mutant("pair", "double_discard", "cl_free(p);", "cl_free(p); cl_free(p);")
    mutant("pair", "missing_null_check", "    if (p == 0)\n        return false;\n", "")
    mutant("table", "late_growth", "t->used >= t->cap / 2", "t->used > t->cap / 2")
    mutant("table", "rehash_old_modulus", "t->keys[j] % n", "t->keys[j] % t->cap")
    mutant("table", "wrong_wrap", "if (h == n)", "if (h == t->cap)")
    mutant("table", "missing_increment", "t->used = t->used + 1;", "")
    mutant("pair", "wrong_result", "s->b = q;\n    return true;", "s->b = q;\n    return false;")
    mutant("pair", "skipped_release", "    cl_free(s->b);\n    s->b = 0;", "    s->b = 0;")
    mutant("pair", "stale_after_install", "cl_free(s->a);\n    cl_free(s->b);\n    s->a = p;",
           "size_t *old = s->a;\n    cl_free(s->a);\n    cl_free(s->b);\n"
           "    s->a = p;\n    s->a[0] = old[0];")

    # Structurally invalid bindings must be rejected before Lean is invoked.
    mutant("table", "wrong_copy_owner", "size_t j = 0;",
           "cl_copy(q, t->keys, t->cap); size_t j = 0;", ("copy from wrong owner",))
    mutant("pair", "duplicate_move", "s->b = q;", "s->b = p;", ("multiple move sites for p",))
    mutant("table", "changed_abi", "Table *t, size_t k, size_t v",
           "Table *t, size_t v, size_t k", (LOCK,))
    mutant("table", "changed_layout", "size_t cap;\n    size_t used;",
           "size_t used;\n    size_t cap;", (LOCK,))
    mutant("table", "changed_spec", "k ≠ 0 ∧ ∃ i", "k = 0 ∧ ∃ i", (LOCK,), "Spec.lean")
    mutant("table", "changed_label", "Table.destroy;", "Table.release;", (LOCK,))
    mutant("table", "tampered_lock", '"schema": 3', '"schema": 2', (LOCK,), "contract.lock")
    mutant("pair", "forbidden_proof", "theorem proved : Claim := by",
           "theorem proved : Claim := by sorry", ("unsupported Lean directive or token sorry",),
           "Proof.lean", 2)

    for label, component, old, new in [
        ("modified_runtime", "runtime/allocator.c", "free(p);", "(void)p;"),
        ("modified_verifier", "core/Multi.lean", "end CL.Heap", "end CL.Heap\n"),
    ]:
        d = tmp/label
        for folder in ("core", "runtime"):
            shutil.copytree(ROOT/folder, d/folder)
        for file in ("authority.json", "clv.py", "lean-toolchain"):
            shutil.copy2(ROOT/file, d/file)
        edit(d/component, old, new)
        rejected.append((label, ("replay", sources["table"], bundles["table"],
                                 (AUTHORITY,), d/"clv.py")))

    for label, file, old, new in [
        ("tampered_bindings", "regions.json", '"q": "s.b"', '"q": "s.a"'),
        ("tampered_receipt", "receipt.json", '"functions": 2', '"functions": 1'),
    ]:
        altered = shutil.copytree(bundles["pair"], tmp/(label+".out"))
        edit(altered/file, old, new)
        rejected.append((label, ("replay", sources["pair"], altered, ("replay mismatch in "+file,))))

    with ThreadPoolExecutor(max_workers=3) as pool:
        controls = [pool.submit(replay, name) for name in sources] + [pool.submit(reformat)]
        for job in controls:
            job.result()
        jobs = [pool.submit(invoke, *args) for _, args in rejected]
        for job in jobs:
            job.result()
    return dict(status="pass", accepted=["replay_pair", "replay_table", "format_same_lock"],
                rejected=[name for name, _ in rejected])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(main(Path(scratch)), separators=(",", ":")))
