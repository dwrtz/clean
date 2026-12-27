#!/usr/bin/env python3
"""Build and replay the M17 segmented resize certificate."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
import incremental,clv,mutex
from clv import ROOT,encode,require,sha
from core import segmented_extract

PIN=ROOT/"segmented-authority.json"
M16="e697c95f022e4906e551e86f33fa7354a0c3178494a2de9217c7537320a17d21"
BASE_RECEIPT="c9e131855a4e03e46b690526c43ebcf51026a47f099d965b1fed517921488a0e"
MODEL=["core/"+name+".lean" for name in ("IncrementalBridge","SegmentedPlan","IncrementalPrefix",
       "SegmentedState","SegmentedCommit","SegmentedCertificate","SegmentedStorage")]
FILES=["segmented.py","segmented.json","segmented_map.h","runtime/segmented_map.c",
       "core/segmented_extract.py",*MODEL]
ADDED=["Inc."+k for k in """
windows alloc_bounds address unique_address store_refines aligned attach_step overhead part_sum
dispose_iff dispose_once releases_once cursor attach_refines failure_balanced denial requested_bound
physical acquired charged total_charge pending_release
""".split()]
CHECKS=incremental.CHECKS+ADDED
INVENTORY={"segmented_map.c","segmented_map.h","segmented_map.o","dispatch.o","Schedule.lean",
           "Checked.lean","receipt.json"}


def authority(d):
    require(incremental.frozen(d)==M16,"M16 release changed")
    return encode(dict(schema=1,base=M16,receipt=BASE_RECEIPT,files=mutex.digests(ROOT,FILES),
                       checks=CHECKS,flags=mutex.CC))


def frozen(d):
    raw=PIN.read_bytes()
    require(raw==authority(d),"unreviewed M17 verifier, source, profile or proof")
    return sha(raw)


def assemble(base,old,scan):
    # Replace the M16 schedule and downstream definitions, retaining its
    # publication interface and proof of the shared public protocol.
    require(base.count(old)==1,"missing or ambiguous M16 schedule")
    shared,_,_=base.partition(old)
    return b"\n".join([shared,scan,*[(ROOT/name).read_bytes() for name in MODEL],
        *[("#print axioms "+name).encode() for name in CHECKS],b""])


def generate(d):
    return assemble(incremental.generate(d),incremental.incremental_extract.extract(ROOT).encode(),
                    segmented_extract.extract(ROOT).encode())


def verify(d,pin):
    return certify(d,pin,incremental.verify(d,M16))


def certify(d,pin,prior):
    base=prior["receipt.json"]
    require(sha(base)==BASE_RECEIPT,"M16 proof or toolchain mismatch")
    rec=json.loads(base)
    bundle={"dispatch.o":prior["dispatch.o"]}
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        (tmp/"runtime").mkdir()
        for name in ("runtime/segmented_map.c","segmented_map.h","epoch_map.h","batch.h","cmap.h"):
            (tmp/name).write_bytes((ROOT/name).read_bytes())
        for name in ("runtime/segmented_map.c","segmented_map.h"):
            bundle[Path(name).name]=(tmp/name).read_bytes()
        scan=segmented_extract.extract(tmp).encode()
        bundle["Schedule.lean"]=scan
        bundle["Checked.lean"]=assemble(prior["Checked.lean"],prior["Schedule.lean"],scan)
        clv.run([clv.frontend.CLANG,*mutex.CC,"-c","runtime/segmented_map.c","-o","segmented_map.o"],tmp)
        bundle["segmented_map.o"]=(tmp/"segmented_map.o").read_bytes()
        # Recover inherited audit order from the pinned, re-checked proof.
        names=[line.removeprefix("#print axioms ").strip()
               for line in prior["Checked.lean"].decode().splitlines() if line.startswith("#print axioms ")]
        # The initial M9 audit directives are inside namespace Project.
        names=[k if "." in k else "Project."+k for k in names]
        require(len(names)==len(rec["axioms"]) and set(names)==set(rec["axioms"]),"M16 audits")
        audit=mutex.prove(tmp,bundle["Checked.lean"],names+ADDED)
    require(all(audit[k]==v for k,v in rec["axioms"].items() if k not in incremental.CHECKS),"changed inherited audit")
    require(frozen(d)==pin,"sources changed during verification")
    bundle["receipt.json"]=encode(dict(schema=1,verifier=pin,m16=M16,incremental_receipt=sha(base),
         extension=mutex.digests(ROOT,FILES),profile=json.loads((ROOT/"segmented.json").read_bytes()),
         toolchain=rec["toolchain"],flags=mutex.CC,axioms=audit,
         extracted=["unitSize","span","beginInit","beginCopy","initStart","copyStart","initEnd",
                    "copyEnd","mirror","block","offset","blocks","cells"],
         publication_profile=incremental.PUBLISH,
         typed_profile=segmented_extract.NEW+segmented_extract.RELEASE+segmented_extract.INHERITED,
         trusted=["typed frontend","correspondence of C executions to modeled SC cuts, publications, clock increments and locks",
                  "guard ownership and final quiescence","compiler, ABI, allocator and pthreads",
                  "native segments, lifetimes and private work to modeled transitions, list manipulation, fallback and batch integration"],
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
    print(a.command,"OK",len(CHECKS),"M17 checks",sha(bundle["receipt.json"]))


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError,KeyError,TypeError,IndexError,subprocess.TimeoutExpired) as exc:
        print("REJECTED",exc,file=sys.stderr)
        sys.exit(1)
