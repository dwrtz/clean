"""Negative tests always refresh *both* candidate manifests."""
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
import compiler as cc

BAD = {
    "read": (dict(guard=63), "64 legal starts required"),
    "skip": (dict(stride=65), "skip must advance"),
    "drop": (dict(possible="0"), "mandatory probe"),
    "overlap": (dict(after="w-1"), "right literal must start"),
    "lane": (dict(spacing=8), "NEON lane spacing"),
    "control": (dict(printable=96), "invalid bytes must stop"),
    "strict": (dict(compare=">"), "selection must include"),
    "leak": (dict(emit="1"), "rejected rows cannot emit"),
    "syntax": ({}, "unsupported grep body"),
    "weaker": ({}, "wrong proposition for CLean.Queries.verified"),
}


def test(job, label, params, negative=None):
    root = job / label
    cc.prepare(root, params)
    src = root / "src"
    if label == "syntax":
        header = src / "QueryG.h"
        header.write_text(header.read_text().replace("total++;", "total+=2;"))
    if label == "weaker":
        (src / "QueryAgent.lean").write_text(
            "\nnamespace CLean.Queries\ntheorem verified : True := by trivial\nend CLean.Queries\n")
    case = cc.project(src, False)
    case.update(cc.verify(root, negative=negative))
    dst = root / "build/verified"
    cc.run(src, "sha256sum", "--quiet", "--strict", "-c", "inputs.sha256")
    for name in (*cc.ENGINE.values(), "QueryAgent.lean", "inputs.sha256"):
        cc.check(cc.digest(src / name) == cc.digest(dst / "source" / name), "capture mismatch")
    cc.check(not (dst / ".verified").exists(), "private receipt leaked")
    print(label, negative or "verified", case["seconds"], flush=True)
    return case


def suite(job):
    p = cc.plan("paired", "packed")
    result = {"valid": test(job, "valid", p), "rewrite": test(job, "rewrite", cc.plan("ends", "inner"))}
    for label, (mutation, why) in BAD.items():
        result[label] = test(job, label, {**p, **mutation}, why)
    cc.check(len({r["source"] for r in result.values()}) == len(result), "manifest reused")
    cc.save(job / "mutations.json", result)


if __name__ == "__main__":
    job = Path(tempfile.mkdtemp(prefix="queries.", dir=cc.BUILD))
    print("Mutation logs in", job, flush=True)
    suite(job)
