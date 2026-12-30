"""Rebuild the reviewed M4 pair. A failed build never changes the active link."""
import os
import platform
import shutil
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
import compiler as cc
import admission
import query_evidence as review
import vote
from compiler import CONTROL, BUILD, check, digest, read, save

LINK = BUILD / "m4-queries"


def expected(out, result):
    snapshot = read(out / "freeze.json")["snapshot"]
    return {t: (snapshot["binaries"] if result["result"][t]["decision"] == "PROMOTE"
                else snapshot["inputs"]["controls"])[t] for t in CONTROL}


def inspect(folder, out, result):
    freeze = read(out / "freeze.json")
    check(digest(folder / "src/run.clean") == freeze["recipe"], "changed project")
    v = folder / "build/verified"
    cc.run(v / "source", "sha256sum", "--quiet", "--strict", "-c", "inputs.sha256")
    check(digest(v / "source/inputs.sha256") == freeze["source"], "changed source")
    check(cc.digest(v / "verified") == freeze["snapshot"]["proof"]["build/verified/verified"],
          "changed receipt")
    check(cc.digest(v / "QueryProof.log") == freeze["snapshot"]["proof"]["build/verified/QueryProof.log"],
          "changed audit")
    for f, sha in freeze["snapshot"]["generated"].items():
        check(digest(v / f) == sha, "changed checked C")
    for t, sha in expected(out, result).items():
        check(digest(folder / "build" / t) == sha, "wrong binary")
    check(read(folder / "approval.json") ==
          dict(review=digest(out / "manifest.sha256"), tests=digest(folder / "tests.txt"),
               proof=digest(folder / "proof.txt"), binaries=expected(out, result),
               stream=admission.inspect(folder / "stream", v / "source")), "stale approval")


def managed():
    check(LINK.is_symlink(), "missing release link")
    dest = Path(os.readlink(LINK))
    check(len(dest.parts) == 2 and dest.name == "build" and dest.parent.name.startswith("query-release."),
          "unmanaged release")
    root = LINK.parent / dest.parent
    check(root.resolve().parent == BUILD.resolve() and not (root / "build").is_symlink(), "invalid release")
    return root


def install(check_only):
    check(platform.system() == "Darwin" and platform.machine() == "arm64", "requires native Apple Silicon")
    cc.controls()
    out = review.RESULTS
    result = review.replay(out)
    if check_only:
        inspect(managed(), out, result)
        return
    if LINK.is_symlink():
        managed()
    else:
        check(not LINK.exists(), "unmanaged release directory")
    frozen = read(out / "freeze.json")
    picks = frozen["selected"]
    folder = Path(tempfile.mkdtemp(prefix="query-release.", dir=BUILD))
    print("Rebuilding", folder, flush=True)
    meta = cc.prepare(folder, cc.plan(picks["cgrep"], picks["cjq"]), True)
    check(all(frozen[k] == v for k,v in meta.items()), "reconstructed different source")
    proof = cc.verify(folder, True)
    check(cc.build(folder) == frozen["snapshot"]["binaries"], "different code generation")
    stream = admission.prove(folder / "stream", folder / "build/verified/source")
    vote.native(folder)
    for t in CONTROL:
        if result["result"][t]["decision"] != "PROMOTE":
            shutil.copyfile(CONTROL[t], folder / "build" / t)
    save(folder / "approval.json",
         dict(review=digest(out / "manifest.sha256"), tests=digest(folder / "tests.txt"),
              proof=proof["log"], binaries=expected(out, result), stream=stream))
    check(review.replay(out) == result, "review changed")
    inspect(folder, out, result)
    # The target is relative to the link's final location.
    os.symlink(folder.name + "/build", folder / "candidate")
    os.replace(folder / "candidate", LINK)
    print("Installed", expected(out, result), "in", LINK)


if __name__ == "__main__":
    check(sys.argv[1:] in ([], ["--check"]), "usage: install.py [--check]")
    install(bool(sys.argv[1:]))
