#!/usr/bin/env python3
"""Build CLean M13 from the M12 release and the typed dispatch kernel."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
import batch, clv, mutex
from clv import ROOT, encode, require, sha
from core import dispatch_extract

PIN = ROOT/"dispatch-authority.json"
M12 = "c1230ed177920fef946ec5b3b602d50db0d690c44ea74e700c9d56789affd5a2"
BASE_RECEIPT = "ce6d8856ba36bb1d9c856ee0e89ce3c961a8c2e2f798eddcb1cc32c7ba45ff12"
MODEL = ["core/Dispatch"+name+".lean" for name in ["Policy","Queue","Certificate"]]
FILES = ["dispatch.py","dispatch.json","dispatch.h","runtime/dispatch.c","core/dispatch_extract.py",*MODEL]
CHECKS = ["Dispatch."+k for k in """
exact_word take_le idle invalid_cap future_head live progress zero_age wait_exact wake full_first
drain_progress stable_deadline wake_serves latency_bound extracted_exact
partition prefix_once locate finish link_exists sequential_projection realizable replies verified closed_service
""".split()]
INVENTORY = batch.INVENTORY | {"dispatch.c","dispatch.h","dispatch.o","Extracted.lean"}


def authority(d):
    require(batch.frozen(d)==M12,"M12 release changed")
    return encode(dict(schema=1,base=M12,receipt=BASE_RECEIPT,files=mutex.digests(ROOT,FILES),
                       checks=CHECKS,flags=mutex.CC))


def frozen(d):
    raw=PIN.read_bytes()
    require(raw==authority(d),"unreviewed change to M13 sources, verifier, model, or profile")
    return sha(raw)


def assemble(base,extracted):
    policy,queue,cert=[(ROOT/name).read_bytes() for name in MODEL]
    return b"\n".join([base,policy,extracted,queue,cert,
        *[("#print axioms "+name).encode() for name in CHECKS],b""])


def generate(d):
    files,unit=clv.read_project(d)
    lean=clv.emit.generate(unit,files["Spec.lean"].decode(),files["Proof.lean"].decode())
    return assemble(batch.assemble(mutex.assemble(lean.encode())),dispatch_extract.emit(ROOT))


def verify(d,pin):
    bundle=batch.verify(d,M12)
    base=bundle.pop("receipt.json")
    require(sha(base)==BASE_RECEIPT,"different M12 bundle or toolchain")
    rec=json.loads(base)
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        (tmp/"runtime").mkdir()
        for name in ["runtime/dispatch.c","dispatch.h","batch.h","cmap.h"]:
            (tmp/name).write_bytes((ROOT/name).read_bytes())
        for name in ["runtime/dispatch.c","dispatch.h"]:
            bundle[Path(name).name]=(tmp/name).read_bytes()
        extracted=dispatch_extract.emit(tmp)
        bundle["Extracted.lean"]=extracted
        bundle["Checked.lean"]=assemble(bundle["Checked.lean"],extracted)
        clv.run([clv.frontend.CLANG,*mutex.CC,"-c","runtime/dispatch.c","-o","dispatch.o"],tmp)
        bundle["dispatch.o"]=(tmp/"dispatch.o").read_bytes()
        names=mutex.table_checks(json.loads(bundle["ir.json"]))+mutex.THEOREMS+batch.CHECKS+CHECKS
        audit=mutex.prove(tmp,bundle["Checked.lean"],names)
    require(all(audit[k]==v for k,v in rec["axioms"].items()),"changed inherited audit")
    require(frozen(d)==pin,"sources changed during verification")
    bundle["receipt.json"]=encode(dict(schema=1,verifier=pin,m12=M12,batch_receipt=sha(base),
         inputs=rec["inputs"],extension=mutex.digests(ROOT,FILES),profile=json.loads((ROOT/"dispatch.json").read_bytes()),
         toolchain=rec["toolchain"],flags=mutex.CC,axioms=audit,
         annotations_erased_object=rec["annotations_erased_object"],
         extracted_policy="runtime/dispatch.c:decide",
         trusted_native_adapters=rec["trusted_native_adapters"]+["cm_decide and cm_dispatch wrappers","owner loop"],
         artifacts={name:sha(data) for name,data in bundle.items()}))
    require(set(bundle)==INVENTORY,"incorrect evidence inventory")
    return bundle


def preflight(dst,pin):
    require(not dst.is_symlink() and {p.name for p in dst.iterdir()}==INVENTORY,"wrong bundle inventory")
    require(all(p.is_file() and not p.is_symlink() for p in dst.iterdir()),"expected regular artifacts")
    receipt=json.loads((dst/"receipt.json").read_bytes())
    require(isinstance(receipt,dict) and receipt.get("verifier")==pin,"wrong verifier")
    require(receipt.get("artifacts")==mutex.digests(dst,INVENTORY-{"receipt.json"}),"artifact changed")


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    sub=cli.add_subparsers(dest="command",required=True)
    for action in ["freeze","emit","verify","replay"]:
        p=sub.add_parser(action)
        p.add_argument("project",type=Path)
        if action in ("verify","replay"):
            p.add_argument("--out",type=Path,required=action=="replay")
    a=cli.parse_args()
    if a.command=="freeze":
        data=authority(a.project)
        with PIN.open("xb") as f:
            f.write(data)
        print("Frozen",frozen(a.project))
        return
    pin=frozen(a.project)
    if a.command=="emit":
        sys.stdout.buffer.write(generate(a.project))
        return
    if a.command=="replay":
        preflight(a.out,pin)
    bundle=verify(a.project,pin)
    if a.command=="replay":
        preflight(a.out,pin)
        for name,data in bundle.items():
            require((a.out/name).read_bytes()==data,"different artifact "+name)
    elif a.out:
        a.out.mkdir(parents=True,exist_ok=False)
        for name,data in bundle.items():
            (a.out/name).write_bytes(data)
    print(a.command,"OK",len(CHECKS),"M13 checks",sha(bundle["receipt.json"]))


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError,KeyError,TypeError,IndexError,subprocess.TimeoutExpired) as exc:
        print("REJECTED",exc,file=sys.stderr)
        sys.exit(1)
