#!/usr/bin/env python3
"""Build and replay the M15 epoch reclamation certificate."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
import atomic,clv,mutex
from clv import ROOT,encode,require,sha
from core import epoch_extract

PIN=ROOT/"epoch-authority.json"
M14="3eccf0fb4f9fcc037b9ff58fb5eacad127061a617d5b506aa0c7519de43ad6e0"
BASE_RECEIPT="6f8c7ec99063fcd538833a5fed7cc6c3daedb082b5e598fb82a516b444b32a05"
MODEL=["core/Epoch"+name+".lean" for name in ["Clock","Lease","Ledger","Certificate"]]
FILES=["epoch.py","epoch.json","epoch_map.h","runtime/epoch_map.c","core/epoch_extract.py",*MODEL]
CHECKS=["Epoch."+k for k in """
layout allocation size_step capacity bounded tick_bounds no_wrap
fold_iff eligible_iff blocks_equal Ticket.stable Scan.contains Scan.exact Old.captured protect late newer
identities was_issued sum_bytes bytes_perm sweep_kept sweep_paid sweep_perm drained accounted retired_valid
realizable never_paid retained exact_id destroy_exact storage online verified
""".split()]
INVENTORY={"epoch_map.c","epoch_map.h","epoch_map.o","dispatch.o","Scan.lean",
           "Checked.lean","receipt.json"}


def authority(d):
    require(atomic.frozen(d)==M14,"M14 release changed")
    return encode(dict(schema=1,base=M14,receipt=BASE_RECEIPT,files=mutex.digests(ROOT,FILES),
                       checks=CHECKS,flags=mutex.CC))


def frozen(d):
    raw=PIN.read_bytes()
    require(raw==authority(d),"unreviewed M15 verifier, source, profile or proof")
    return sha(raw)


def assemble(base,scan):
    return b"\n".join([base,scan,*[(ROOT/name).read_bytes() for name in MODEL],
        *[("#print axioms "+name).encode() for name in CHECKS],b""])


def generate(d):
    return assemble(atomic.generate(d),epoch_extract.extract(ROOT).encode())


def verify(d,pin):
    prior=atomic.verify(d,M14)
    base=prior["receipt.json"]
    require(sha(base)==BASE_RECEIPT,"M14 proof or toolchain mismatch")
    rec=json.loads(base)
    bundle={"dispatch.o":prior["dispatch.o"]}
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        (tmp/"runtime").mkdir()
        for name in ("runtime/epoch_map.c","epoch_map.h","batch.h","cmap.h"):
            (tmp/name).write_bytes((ROOT/name).read_bytes())
        for name in ("runtime/epoch_map.c","epoch_map.h"):
            bundle[Path(name).name]=(tmp/name).read_bytes()
        scan=epoch_extract.extract(tmp).encode()
        bundle["Scan.lean"]=scan
        bundle["Checked.lean"]=assemble(prior["Checked.lean"],scan)
        clv.run([clv.frontend.CLANG,*mutex.CC,"-c","runtime/epoch_map.c","-o","epoch_map.o"],tmp)
        bundle["epoch_map.o"]=(tmp/"epoch_map.o").read_bytes()
        # Recover inherited audit order from the pinned, re-checked proof.
        names=[line.removeprefix("#print axioms ").strip()
               for line in prior["Checked.lean"].decode().splitlines() if line.startswith("#print axioms ")]
        # The initial M9 audit directives are inside namespace Project.
        names=[k if "." in k else "Project."+k for k in names]
        require(len(names)==len(rec["axioms"]) and set(names)==set(rec["axioms"]),"M14 audits")
        audit=mutex.prove(tmp,bundle["Checked.lean"],names+CHECKS)
    require(all(audit[k]==v for k,v in rec["axioms"].items()),"changed inherited audit")
    require(frozen(d)==pin,"sources changed during verification")
    bundle["receipt.json"]=encode(dict(schema=1,verifier=pin,m14=M14,atomic_receipt=sha(base),
         extension=mutex.digests(ROOT,FILES),profile=json.loads((ROOT/"epoch.json").read_bytes()),
         toolchain=rec["toolchain"],flags=mutex.CC,axioms=audit,
         extracted=["scan minimum over sampled slots","cm_collect eligibility"],
         typed_profile=epoch_extract.NEW+epoch_extract.INHERITED,
         trusted=["typed frontend","correspondence of C executions to modeled SC cuts, publications, clock increments and locks",
                  "guard ownership and final quiescence","compiler, ABI, allocator and pthreads",
                  "native writer, migration, list manipulation, fallback and batch integration"],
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
    print(a.command,"OK",len(CHECKS),"M15 checks",sha(bundle["receipt.json"]))


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError,KeyError,TypeError,IndexError,subprocess.TimeoutExpired) as exc:
        print("REJECTED",exc,file=sys.stderr)
        sys.exit(1)
