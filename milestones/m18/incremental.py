#!/usr/bin/env python3
"""Build and replay the M16 incremental resize certificate."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
import epoch,clv,mutex
from clv import ROOT,encode,require,sha
from core import incremental_extract

PIN=ROOT/"incremental-authority.json"
M15="7a9bcb6a574b56a17af279027c76653f4547541a1e60321a8203fa45da798ba3"
BASE_RECEIPT="0284ae94716afc47de16704453e516117c92407fc0f7d4216d4d3669c781cdd3"
MODEL=["core/Incremental"+name+".lean" for name in ("Bridge","Plan","Prefix","State","Commit","Certificate")]
PUBLISH="core/IncrementalPublish.lean"
FILES=["incremental.py","incremental.json","incremental_map.h","runtime/incremental_map.c",
       "core/incremental_extract.py",PUBLISH,*MODEL]
CHECKS=["Inc."+k for k in """
skip missing copy_one unit_exact double setup slice deadline budget
found unique start room advance_ok transfer_ok after_count outside prefix_write inside
initial_valid bounds ready no_gap init_step mirror_test mirrored maintained
finish complete first cutover put_refines private_exact rollback_exact reserve_once
transfer_ownership teardown projects Machine.valid verified
""".split()]
INVENTORY={"incremental_map.c","incremental_map.h","incremental_map.o","dispatch.o","Schedule.lean",
           "Checked.lean","receipt.json"}


def authority(d):
    require(epoch.frozen(d)==M15,"M15 release changed")
    return encode(dict(schema=1,base=M15,receipt=BASE_RECEIPT,files=mutex.digests(ROOT,FILES),
                       checks=CHECKS,flags=mutex.CC))


def frozen(d):
    raw=PIN.read_bytes()
    require(raw==authority(d),"unreviewed M16 verifier, source, profile or proof")
    return sha(raw)


def assemble(base,scan):
    # Reinstantiate the same history/probe/epoch proofs with the M16
    # publication interface. The unchanged M15 proof is checked separately.
    bulk=(ROOT/"core/AtomicPublish.lean").read_bytes()
    require(base.count(bulk)==1,"publication boundary missing or ambiguous")
    specialized=base.replace(bulk,(ROOT/PUBLISH).read_bytes())
    return b"\n".join([specialized,scan,*[(ROOT/name).read_bytes() for name in MODEL],
        *[("#print axioms "+name).encode() for name in CHECKS],b""])


def generate(d):
    return assemble(epoch.generate(d),incremental_extract.extract(ROOT).encode())


def verify(d,pin):
    prior=epoch.verify(d,M15)
    base=prior["receipt.json"]
    require(sha(base)==BASE_RECEIPT,"M15 proof or toolchain mismatch")
    rec=json.loads(base)
    bundle={"dispatch.o":prior["dispatch.o"]}
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        (tmp/"runtime").mkdir()
        for name in ("runtime/incremental_map.c","incremental_map.h","epoch_map.h","batch.h","cmap.h"):
            (tmp/name).write_bytes((ROOT/name).read_bytes())
        for name in ("runtime/incremental_map.c","incremental_map.h"):
            bundle[Path(name).name]=(tmp/name).read_bytes()
        scan=incremental_extract.extract(tmp).encode()
        bundle["Schedule.lean"]=scan
        bundle["Checked.lean"]=assemble(prior["Checked.lean"],scan)
        clv.run([clv.frontend.CLANG,*mutex.CC,"-c","runtime/incremental_map.c","-o","incremental_map.o"],tmp)
        bundle["incremental_map.o"]=(tmp/"incremental_map.o").read_bytes()
        # Recover inherited audit order from the pinned, re-checked proof.
        names=[line.removeprefix("#print axioms ").strip()
               for line in prior["Checked.lean"].decode().splitlines() if line.startswith("#print axioms ")]
        # The initial M9 audit directives are inside namespace Project.
        names=[k if "." in k else "Project."+k for k in names]
        require(len(names)==len(rec["axioms"]) and set(names)==set(rec["axioms"]),"M15 audits")
        audit=mutex.prove(tmp,bundle["Checked.lean"],names+CHECKS)
    require(all(audit[k]==v for k,v in rec["axioms"].items()),"changed inherited audit")
    require(frozen(d)==pin,"sources changed during verification")
    bundle["receipt.json"]=encode(dict(schema=1,verifier=pin,m15=M15,epoch_receipt=sha(base),
         extension=mutex.digests(ROOT,FILES),profile=json.loads((ROOT/"incremental.json").read_bytes()),
         toolchain=rec["toolchain"],flags=mutex.CC,axioms=audit,
         extracted=["unitSize","initStart","copyStart","initEnd","copyEnd","mirror"],
         publication_profile=PUBLISH,
         typed_profile=incremental_extract.NEW+incremental_extract.INHERITED,
         trusted=["typed frontend","correspondence of C executions to modeled SC cuts, publications, clock increments and locks",
                  "guard ownership and final quiescence","compiler, ABI, allocator and pthreads",
                  "native buffers and private work to modeled transitions, list manipulation, fallback and batch integration"],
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
    print(a.command,"OK",len(CHECKS),"M16 checks",sha(bundle["receipt.json"]))


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError,KeyError,TypeError,IndexError,subprocess.TimeoutExpired) as exc:
        print("REJECTED",exc,file=sys.stderr)
        sys.exit(1)
