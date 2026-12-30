"""Build the reviewed M4 target next to the unchanged generic Apple CLI."""
import argparse
import os
import platform
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
import evidence
from race import (BLOOD, BUILD, HERE, RESULTS, check, digest, production, read, run,
                  save, snapshot, stage, valid)

LINK = BUILD / "m4"


def approved(out, pin):
    check(digest(out / "manifest.sha256") == pin, "unreviewed archive")
    run(out, "sha256sum", "--quiet", "--strict", "-c", "manifest.sha256")
    info, name, result = evidence.review(out)
    check(result["decision"] == "PROMOTE", "promotion veto")
    return info, name


def control(info):
    current = production()
    check(all(current[k] == info[k] for k in ("ledger", "receipt", "compiler", "recipe", "flags"))
          and digest(BUILD / "cgrep") == info["binaries"]["stock"]["binary"],
          "different production build or compiler")


def verify(root, info, name, pin):
    freeze = read(RESULTS / "holdout/freeze.json")
    proof = read(root / "proof.json")
    stress = read(root / "stress.json")
    cap = read(root / "capacity.json")
    valid(root / "src", info["binaries"][name])
    evidence.capacity.validate(cap)
    check(snapshot(root, info, name) == proof["snapshot"] == freeze["proof"]["snapshot"]
          and digest(root / "proof.txt") == proof["log"] == freeze["proof"]["log"]
          and proof["name"] == name and proof["proof_seconds"] > 0
          and all(stress[k] == freeze["stress"][k] for k in
                  ("name", "regular", "tsan", "remainder", "script"))
          and stress["source"] == cap["source"] == info["binaries"][name]["source"]
          and stress["binary"] == freeze["binaries"][name]
          and read(root / "build/approval.json") == receipt(root, pin, name), "stale M4 build")


def receipt(root, pin, name):
    return dict(archive=pin, name=name, tests=digest(root / "stress.json"),
                workers=digest(root / "capacity.json"), proof=digest(root / "proof.json"),
                binary=digest(root / "build/cgrep"))


def managed_root(link):
    check(link.is_symlink(), "missing M4 release")
    target = Path(os.readlink(link))
    check(len(target.parts) == 2 and target.parent.name.startswith("release-m4.")
          and target.name == "build", "unmanaged M4 link")
    root = link.parent / target.parent
    check(root.resolve().parent == link.parent.resolve() and not (root / "build").is_symlink(),
          "unexpected M4 release path")
    return root


def main(check_only):
    check(platform.system() == "Darwin" and platform.machine() == "arm64", "requires native Apple Silicon")
    if not check_only:
        if LINK.is_symlink():
            managed_root(LINK)
            LINK.unlink()
        check(not LINK.exists(), "build/m4 is not a managed link")
        run(BLOOD, "make", "build/cgrep", "build/tune-replay")
    path = HERE / "approved.sha256"
    pin = path.read_text().strip()
    info, name = approved(RESULTS, pin)
    control(info)
    if check_only:
        verify(managed_root(LINK), info, name, pin)
    else:
        root = Path(tempfile.mkdtemp(dir=BUILD, prefix="release-m4."))
        stage(RESULTS, root, False)
        check(pin == path.read_text().strip() and approved(RESULTS, pin) == (info, name),
              "approval changed during build")
        control(info)
        save(root / "build/approval.json", receipt(root, pin, name))
        verify(root, info, name, pin)
        os.symlink(root.name + "/build", LINK)
    print("Matched promoted M4 cgrep", digest(LINK / "cgrep"), "in build/m4/cgrep")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="audit the current M4 release without rebuilding")
    main(parser.parse_args().check)
