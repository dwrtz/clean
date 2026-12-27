#!/usr/bin/env python3
"""Rebuild the pinned M11 map and verify an M12 grouped execution."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
import clv
import mutex
from clv import ROOT, encode, require, sha

MODEL = ["core/"+k+".lean" for k in
         ["Grouping","BatchHistory","BatchExec","BatchCertificate","BatchSwap"]]
FILES = ["batch.py","batch.json","batch.h","runtime/batch.c",*MODEL]
PIN = ROOT/"batch-authority.json"
M11 = "b8659d63e6b66a97a247b01c50b146c0131bef1596a56f6ca1503b9e3ca7a3ef"
CHECKS = ["Batch."+k for k in """
mem_bucket mem_touched plan_member plan_sorted plan_stable plan_perm plan_length fast_lock
fast_path chains Chain.walk_exact readback oversize native_plan lock_count mask_eq_mod masked_plan
addr_ok addr_batch addr_slot perm stable script_ok block_ok full_focus focus_prefix complete_slot
local_events points count_writes once legal returned good extend executable untouched serial linear
slot_run write_denied all_results retirement verified reorder interleaved
""".split()]
INVENTORY = (mutex.INVENTORY-{"cmap.o"})|{"batch.o","batch.c"}


def authority(d):
    require(mutex.frozen(d)==M11,"M11 map, dependencies, or project differ")
    return encode(dict(schema=1,base=M11,files=mutex.digests(ROOT,FILES),checks=CHECKS,flags=mutex.CC))


def frozen(d):
    expected = PIN.read_bytes()
    require(expected==authority(d),"unreviewed change to M12 wrapper, verifier, or model")
    return sha(expected)


def assemble(code):
    return b"\n".join([code,*((ROOT/name).read_bytes() for name in MODEL),
                       *[("#print axioms "+name).encode() for name in CHECKS],b""])


def verify(d,pin):
    bundle = mutex.verify(d,M11)
    base = bundle.pop("receipt.json")
    rec = json.loads(base)
    # batch.c incorporates cmap.c in one translation unit. Do not double-link.
    bundle.pop("cmap.o")
    bundle["Checked.lean"] = assemble(bundle["Checked.lean"])
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        (tmp/"runtime").mkdir()
        for name in ("runtime/cmap.c","runtime/batch.c","table.h","cmap.h","batch.h"):
            (tmp/name).write_bytes((ROOT/name).read_bytes())
        bundle["batch.c"] = (tmp/"runtime/batch.c").read_bytes()
        clv.run([clv.frontend.CLANG,*mutex.CC,"-c","runtime/batch.c","-o","batch.o"],tmp)
        bundle["batch.o"] = (tmp/"batch.o").read_bytes()
        names = mutex.table_checks(json.loads(bundle["ir.json"]))+mutex.THEOREMS+CHECKS
        audit = mutex.prove(tmp,bundle["Checked.lean"],names)
    require(all(audit[k]==v for k,v in rec["axioms"].items()),"changed inherited audit")
    require(frozen(d)==pin,"project changed while verifying")
    report = dict(schema=1,verifier=pin,m11=M11,map_receipt=sha(base),
                  inputs=rec["inputs"],extension=mutex.digests(ROOT,FILES),
                  profile=json.loads((ROOT/"batch.json").read_bytes()),toolchain=rec["toolchain"],
                  axioms=audit,annotations_erased_object=rec["annotations_erased_object"],
                  trusted_native_adapters=["runtime/cmap.c","runtime/batch.c"],
                  artifacts={name:sha(data) for name,data in bundle.items()})
    bundle["receipt.json"] = encode(report)
    require(set(bundle)==INVENTORY,"unexpected artifact inventory")
    return bundle


def preflight(dst,pin):
    require(not dst.is_symlink() and {p.name for p in dst.iterdir()}==INVENTORY,"wrong bundle inventory")
    require(all(p.is_file() and not p.is_symlink() for p in dst.iterdir()),"expected regular artifacts")
    receipt = json.loads((dst/"receipt.json").read_bytes())
    require(isinstance(receipt,dict) and receipt.get("verifier")==pin,"wrong verifier")
    require(receipt.get("artifacts")==mutex.digests(dst,INVENTORY-{"receipt.json"}),"artifact changed")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest="command",required=True)
    for action in ["freeze","emit","verify","replay"]:
        p = sub.add_parser(action)
        p.add_argument("project",type=Path)
        if action in ("verify","replay"):
            p.add_argument("--out",type=Path,required=action=="replay")
    a = cli.parse_args()
    if a.command=="freeze":
        data = authority(a.project)
        with PIN.open("xb") as f:
            f.write(data)
        print("Frozen",frozen(a.project))
        return
    pin = frozen(a.project)
    if a.command=="emit":
        files,unit = clv.read_project(a.project)
        code = clv.emit.generate(unit,files["Spec.lean"].decode(),files["Proof.lean"].decode())
        sys.stdout.buffer.write(assemble(mutex.assemble(code.encode())))
        return
    if a.command=="replay":
        preflight(a.out,pin)
    bundle = verify(a.project,pin)
    if a.command=="replay":
        preflight(a.out,pin)
        for name,data in bundle.items():
            require((a.out/name).read_bytes()==data,"different archive artifact "+name)
    elif a.out:
        a.out.mkdir(parents=True,exist_ok=False)
        for name,data in bundle.items():
            (a.out/name).write_bytes(data)
    print(a.command,"OK",len(CHECKS),"M12 checks",sha(bundle["receipt.json"]))


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError,TypeError,KeyError,subprocess.TimeoutExpired) as exc:
        print("REJECTED",exc,file=sys.stderr)
        sys.exit(1)
