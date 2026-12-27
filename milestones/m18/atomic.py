#!/usr/bin/env python3
"""Verify the M14 read provider and its relation to the map history."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
import batch,clv,dispatch,mutex
from clv import ROOT,encode,require,sha
from core import atomic_extract

PIN=ROOT/"atomic-authority.json"
M13="2f20acfe4d2f9c321189d1b184406432748e2631af8547fe5d43dbe1b390dfd4"
BASE_RECEIPT="a0466f740db8e0335aecde785eaaff99553e8f29822b7f220385d5ac20bf47c7"
MODEL=["core/Atomic"+name+".lean" for name in
       ["Probe","Lifetime","Publish","Read","Order","History","Certificate"]]
FILES=["atomic.py","atomic.json","atomic_map.h","runtime/atomic_map.c","core/atomic_extract.py",*MODEL]
CHECKS=["LF."+k for k in """
carry probe_room probe_bounds probe_loop probe_observed observed_spec probe_total probe_sound
extracted_route extracted_eq extracted_total extracted_reply
Life.growth_safe Life.guard_exact Life.geometric Life.safe_blocks Life.attempt_step Life.denied
Life.accounted Life.chain Life.exact_id Life.balance Life.protected_step Life.retained
Life.collect_exact Life.retired Life.close_exact
stationary advance_trans alloc_limit publish_possible publish_sound tick_sound
World.sound World.advances World.stamp_range World.stamp_mono World.retired_frozen
World.last_active World.frames World.bounded_read World.read_point
World.serial World.local_append World.public_append World.local_projection World.insert_read
World.legal World.realize World.linearizable chain_step World.during World.live_root
World.read_refinement World.progress World.verified
""".split()]
# A client links only the M14 provider and the unchanged dispatcher.
INVENTORY={"atomic_map.c","atomic_map.h","atomic_map.o","dispatch.o","Reader.lean",
           "Checked.lean","receipt.json"}


def authority(d):
    require(dispatch.frozen(d)==M13,"M13 release changed")
    return encode(dict(schema=1,base=M13,receipt=BASE_RECEIPT,files=mutex.digests(ROOT,FILES),
                       checks=CHECKS,flags=mutex.CC))


def frozen(d):
    raw=PIN.read_bytes()
    require(raw==authority(d),"unreviewed change to M14 verifier, sources, profile or proofs")
    return sha(raw)


def assemble(base,reader):
    proof=[(ROOT/name).read_bytes() for name in MODEL]
    return b"\n".join([base,proof[0],reader,*proof[1:],
        *[("#print axioms "+name).encode() for name in CHECKS],b""])


def generate(d):
    return assemble(dispatch.generate(d),atomic_extract.emit(ROOT))


def verify(d,pin):
    prior=dispatch.verify(d,M13)
    base=prior["receipt.json"]
    require(sha(base)==BASE_RECEIPT,"M13 proof or toolchain mismatch")
    rec=json.loads(base)
    bundle={"dispatch.o":prior["dispatch.o"]}
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        (tmp/"runtime").mkdir()
        for name in ("runtime/atomic_map.c","atomic_map.h","batch.h","cmap.h"):
            (tmp/name).write_bytes((ROOT/name).read_bytes())
        for name in ("runtime/atomic_map.c","atomic_map.h"):
            bundle[Path(name).name]=(tmp/name).read_bytes()
        reader=atomic_extract.emit(tmp)
        bundle["Reader.lean"]=reader
        bundle["Checked.lean"]=assemble(prior["Checked.lean"],reader)
        clv.run([clv.frontend.CLANG,*mutex.CC,"-c","runtime/atomic_map.c","-o","atomic_map.o"],tmp)
        bundle["atomic_map.o"]=(tmp/"atomic_map.o").read_bytes()
        names=(mutex.table_checks(json.loads(prior["ir.json"]))+mutex.THEOREMS+batch.CHECKS+
               dispatch.CHECKS+CHECKS)
        audit=mutex.prove(tmp,bundle["Checked.lean"],names)
    require(all(audit[k]==v for k,v in rec["axioms"].items()),"changed inherited audit")
    require(frozen(d)==pin,"sources changed during verification")
    bundle["receipt.json"]=encode(dict(schema=1,verifier=pin,m13=M13,dispatch_receipt=sha(base),
         extension=mutex.digests(ROOT,FILES),profile=json.loads((ROOT/"atomic.json").read_bytes()),
         toolchain=rec["toolchain"],flags=mutex.CC,axioms=audit,
         extracted=["select_shard","cm_get","read_slot"],
         trusted=["typed translation","C atomics to sampled frames","native publications and migration",
                  "pthread and allocator semantics","quiescent barrier","batch and owner integration"],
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
    print(a.command,"OK",len(CHECKS),"M14 checks",sha(bundle["receipt.json"]))


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError,KeyError,TypeError,IndexError,subprocess.TimeoutExpired) as exc:
        print("REJECTED",exc,file=sys.stderr)
        sys.exit(1)
