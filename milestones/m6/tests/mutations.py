"""End-to-end controls for the frozen CLI. All edits and bundles are disposable."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "clv.py"
PROJECTS = {"bag": "projects/bag", "dual": "projects/dual", "fill": "fixtures/fill",
            "cursor": "projects/advance_mod", "binary": "projects/binary", "linear": "projects/linear"}


def invoke(command, project, output=None, expected=(), cli=CLI):
    args = [sys.executable, "-B", str(cli), command, str(project)]
    if output:
        args.extend(("--out", str(output)))
    proc = subprocess.run(args, capture_output=True, text=True, timeout=150)
    if expected:
        if (proc.returncode != 1 or not proc.stderr.startswith("REJECTED ")
                or not all(fragment in proc.stderr for fragment in expected)
                or proc.stdout or (command == "verify" and output.exists())):
            raise RuntimeError(f"{project}: expected rejection {expected}, got {proc}")
    elif proc.returncode or not proc.stdout.startswith("Locked " if command == "lock" else command+" OK"):
        raise RuntimeError(f"positive control failed: {proc}")


def edit(path, old, new):
    source = path.read_text()
    if source.count(old) != 1:
        raise ValueError(f"{path}: expected exactly one {old!r}")
    path.chmod(0o600)
    path.write_text(source.replace(old, new))


def check(tmp):
    passed, rejected = [], []

    def copy(label, project):
        return shutil.copytree(ROOT / PROJECTS[project], tmp / label)

    def negative(label, project, expected, cli=CLI, replay=None):
        invoke("replay" if replay else "verify", project, replay or tmp/(label+".out"), expected, cli)
        rejected.append(label)

    # Verify every pristine project first. A broken proof cannot stand in for
    # rejection of a changed C implementation.
    for name in PROJECTS:
        invoke("verify", copy(name, name), tmp/(name+".out"))
        passed.append(name)
    formatted = copy("formatted", "fill")
    edit(formatted/"unit.c", "dst[i] = x;", "dst [ i ]  =  x ;")
    invoke("verify", formatted, tmp/"formatted.out")
    if (tmp/"formatted.out/unit.o").read_bytes() != (tmp/"fill.out/unit.o").read_bytes():
        raise RuntimeError("formatting changed object code")
    passed.append("format_same_lock")

    for name, label, old, new in [
        ("bag", "bag_overfill", "b->len >= b->cap", "b->len > b->cap"),
        ("dual", "dual_wrong_end", "s->data[s->cap - s->right - 1] = x", "s->data[s->left] = x"),
        ("fill", "fill_overrun", "i < n", "i <= n"),
        ("binary", "binary_upper_bound", "keys[mid] < x", "keys[mid] <= x"),
        ("linear", "linear_read_past_end", "i < n && keys[i] < x", "keys[i] < x && i < n"),
        ("cursor", "cursor_no_wrap", "(pos + 1) % cap", "pos + 1"),
    ]:
        d = copy(label, name)
        edit(d/"unit.c", old, new)
        negative(label, d, ("Checked.lean:", "error"))

    for label, file, old, new in [
        ("stale_spec", "Spec.lean", "a.p_n ≤ a.p_dst.size", "a.p_n < a.p_dst.size"),
        ("changed_label", "unit.c", "Demo.fill", "Demo.other"),
        ("changed_abi", "unit.c", "size_t n, size_t x", "size_t x, size_t n"),
    ]:
        d = copy(label, "fill")
        edit(d/file, old, new)
        negative(label, d, ("contract, labels or ABI changed",))

    # Relock deliberately changed specs to exercise the witness obligations
    # themselves, beyond the contract-lock check.
    for label in ("missing_witness", "false_witness"):
        d = copy(label, "fill")
        spec = d/"Spec.lean"
        if label == "missing_witness":
            source = spec.read_text()
            edit(spec, source[source.index("theorem witness"):source.index("end F_fill")], "")
            reason = ("Checked.lean:", "F_fill.witness")
        else:
            edit(spec, "7⟩, 1, 42", "7⟩, 3, 42")
            reason = ("Checked.lean:", "unsolved goals", "False")
        (d/"contract.lock").unlink()
        invoke("lock", d)
        negative(label, d, reason)

    d = copy("forbidden", "fill")
    edit(d/"Proof.lean", "intro a legal room", "sorry")
    negative("forbidden_proof", d, ("unsupported Lean directive or token sorry",))

    evidence = tmp/"fill.out"
    invoke("replay", tmp/"fill", evidence)
    passed.append("clean_replay")
    # Use a byte-for-byte copy of the verifier and its original authority.
    cloned = tmp/"verifier"
    shutil.copytree(ROOT/"core", cloned/"core")
    for name in ("clv.py", "lean-toolchain", "authority.json"):
        shutil.copy2(ROOT/name, cloned/name)
    edit(cloned/"core/Semantics.lean", "end CL", "end CL\n")
    negative("changed_verifier", tmp/"fill", ("verifier differs from authority.json",),
             cli=cloned/"clv.py", replay=evidence)
    edit(evidence/"receipt.json", '"functions": 1', '"functions": 2')
    negative("tampered_receipt", tmp/"fill", ("replay mismatch in receipt.json",), replay=evidence)
    return dict(status="pass", accepted=passed, rejected=rejected)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(check(Path(scratch)), separators=(",", ":")))
