#!/usr/bin/env python3
"""Rebuild the M9 shard and check its composition with M11's mutex protocol."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
import clv
from clv import ROOT, encode, require, sha

MODEL = ["core/"+m+".lean" for m in
         ["Shard","History","Linear","Isolation","Progress","Lifetime","Certificate"]]
FILES = ["mutex.py","mutex.json","table.h","cmap.h","runtime/cmap.c",*MODEL]
PROJECT = ["unit.c","Spec.lean","Proof.lean","contract.lock"]
TRUST = ROOT/"mutex-authority.json"
CC = [clv.frontend.FLAGS[0],"-std=c17","-O3","-fno-lto","-pthread","-Wall","-Wextra","-Werror","-I."]
THEOREMS = ["CM."+name for name in """
empty_good empty_view view_maps view_missing exists_exec refines put_failure exists_destroy destroyed
routed start_safe preservation safe serialized per_call linearizable owner protected_table commute
overlap failed_point progress finite_ids decreases drain_bound drain size_safe unwind_order
initialized_prefix startup_safe startup_success startup_denied startup_skipped can_close tear_order
tear_destroy close_safe close_locks released_once drains guarantee verified
""".split()]
INVENTORY = {"unit.o","allocator.o","cmap.o","cmap.c","Checked.lean","ir.json",
             "obligations.json","regions.json","receipt.json"}


def digests(root,names):
    return {name:sha((root/name).read_bytes()) for name in names}


def authority(d):
    return encode(dict(schema=1,base=clv.frozen(),files=digests(ROOT,FILES),
                       project=digests(d,PROJECT),cc=CC,goals=THEOREMS))


def frozen(d):
    expected = TRUST.read_bytes()
    require(expected==authority(d),"unreviewed change to M9 shard, M11 protocol, wrapper or verifier")
    return sha(expected)


def audit(names,raw):
    closures = {}
    text = " ".join(raw.decode().split())
    for name in names:
        m = re.match(re.escape("'"+name+"' ")+
                     r"(?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",text)
        require(m,"missing or unexpected Lean audit for "+name+" "+text[:200])
        used = set(m[1].split(", ")) if m[1] else set()
        require(used <= clv.ALLOWED,"disallowed assumptions in "+name)
        closures[name] = sorted(used)
        text = text[m.end():].strip()
    require(not text,"unexpected output after theorem audit")
    return closures


def table_checks(unit):
    return ["Project."+prefix+f["name"] for f in unit["functions"]
            for prefix in ("checked_","possible_")]+["Project.lifetime","Project.accounted"]


def assemble(code):
    return b"\n".join([code,*((ROOT/name).read_bytes() for name in MODEL),
                       *[("#print axioms "+name).encode() for name in THEOREMS],b""])


def prove(tmp,code,names):
    (tmp/"Checked.lean").write_bytes(code)
    return audit(names,clv.run([clv.LEAN,*clv.LEAN_FLAGS,"Checked.lean"],tmp))


def verify(d,pin):
    # Always rebuild from actual project sources, even on evidence replay.
    bundle = clv.verify(d,clv.frozen())
    base = bundle.pop("receipt.json")
    rec = json.loads(base)
    require(rec["annotations_erased_object"]==rec["artifacts"]["unit.o"],"worker erasure mismatch")
    bundle["Checked.lean"] = assemble(bundle["Checked.lean"])
    names = table_checks(json.loads(bundle["ir.json"]))+THEOREMS
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        (tmp/"runtime").mkdir()
        for name in ("runtime/cmap.c","table.h","cmap.h"):
            (tmp/name).write_bytes((ROOT/name).read_bytes())
        bundle["cmap.c"] = (tmp/"runtime/cmap.c").read_bytes()
        clv.run([clv.frontend.CLANG,*CC,"-c","runtime/cmap.c","-o","cmap.o"],tmp)
        bundle["cmap.o"] = (tmp/"cmap.o").read_bytes()
        closures = prove(tmp,bundle["Checked.lean"],names)
    require(all(closures[name]==used for name,used in rec["axioms"].items()),"shard audit mismatch")
    require(frozen(d)==pin,"project or verifier changed during verification")
    report = dict(schema=1,verifier=pin,base=rec["verifier"],table_receipt=sha(base),
                  inputs=digests(d,PROJECT),extension=digests(ROOT,FILES),profile=json.loads((ROOT/"mutex.json").read_bytes()),
                  toolchain={**rec["toolchain"],"wrapper_flags":CC},axioms=closures,
                  annotations_erased_object=rec["annotations_erased_object"],
                  artifacts={name:sha(data) for name,data in bundle.items()},
                  trusted_native_adapter="runtime/cmap.c")
    bundle["receipt.json"] = encode(report)
    require(set(bundle)==INVENTORY,"unexpected build output")
    return bundle


def preflight(d,pin):
    require(not d.is_symlink() and {p.name for p in d.iterdir()}==INVENTORY,"wrong bundle inventory")
    require(all(p.is_file() and not p.is_symlink() for p in d.iterdir()),"expected regular artifacts")
    r = json.loads((d/"receipt.json").read_bytes())
    require(isinstance(r,dict) and r.get("verifier")==pin,"wrong verifier")
    require(r.get("artifacts")==digests(d,INVENTORY-{"receipt.json"}),"corrupted evidence")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="cmd",required=True)
    for name in ["freeze","emit","verify","replay"]:
        cmd = sub.add_parser(name)
        cmd.add_argument("project",type=Path)
        if name in ("verify","replay"):
            cmd.add_argument("--out",type=Path,required=name=="replay")
    a = p.parse_args()
    d = a.project
    if a.cmd=="freeze":
        content = authority(d)
        with TRUST.open("xb") as fp:
            fp.write(content)
        print("Frozen",frozen(d))
        return
    pin = frozen(d)
    if a.cmd=="emit":
        files,unit = clv.read_project(d)
        code = clv.emit.generate(unit,files["Spec.lean"].decode(),files["Proof.lean"].decode())
        sys.stdout.buffer.write(assemble(code.encode()))
        return
    if a.cmd=="replay":
        preflight(a.out,pin)
    bundle = verify(d,pin)
    if a.cmd=="replay":
        preflight(a.out,pin)
        for name,content in bundle.items():
            require((a.out/name).read_bytes()==content,"artifact differs: "+name)
    elif a.out:
        a.out.mkdir(parents=True,exist_ok=False)
        for name,content in bundle.items():
            (a.out/name).write_bytes(content)
    print(a.cmd,"OK",len(THEOREMS),"M11 checks",sha(bundle["receipt.json"]))


if __name__=="__main__":
    try:
        main()
    except (OSError,ValueError,KeyError,TypeError,subprocess.TimeoutExpired) as exc:
        print("REJECTED",exc,file=sys.stderr)
        sys.exit(1)
