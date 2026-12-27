#!/usr/bin/env python3
"""Check three CLean M18 configurations against one parameterized Lean model."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
import segmented,incremental,clv,mutex
from clv import ROOT,encode,require,sha
from core import delayed_extract as extract

PIN=ROOT/"delayed-authority.json"
M17="e92c8f5b11011bf690fa7daa1d00eabd4277c13614fec7a9b4333a58f4bf9f64"
BASE_RECEIPT="1d2d7964c0aa96fcfb10a3b0addfb65987140aa2ed443b569e0889d339242d0b"
BASE_PROOF="0a77695a7ec8ead6c51f6c8a02fd5f4e51014f29f488f7a44b60abe87cbd0d75"
MODEL=["core/"+name+".lean" for name in ("IncrementalBridge","IncrementalPrefix","DelayedPlan",
       "DelayedState","DelayedCommit","DelayedCertificate","DelayedCosts")]
FILES=["delayed.py","delayed.json","delayed_map.h","runtime/delayed_map.c","core/delayed_extract.py",*MODEL]
ADDED=["Inc."+name for name in """
windows arithmetic minimal latest cumulative work_exact exposure_exact ordering
large_profiles bytes_exact grant_irrelevant denial
""".split()]
CHECKS=incremental.CHECKS+ADDED
OBJECTS=("delayed_map.o","fast.o","smooth.o")
INVENTORY={"delayed_map.c","delayed_map.h","dispatch.o","Schedule.lean","Checked.lean","receipt.json",*OBJECTS}


def authority(d):
    require(segmented.frozen(d)==M17,"M17 release changed")
    return encode(dict(schema=1,base=M17,proof=BASE_PROOF,receipt=BASE_RECEIPT,
                       files=mutex.digests(ROOT,FILES),checks=CHECKS,flags=mutex.CC,profiles=extract.FLAGS))


def frozen(d):
    raw=PIN.read_bytes()
    require(raw==authority(d),"unreviewed M18 input, protocol, profile or proof")
    return sha(raw)


def inherited(d):
    # Regenerate the full predecessor from source and check its identity.
    # M18 checks the entire shared proof with its own private transition.
    # The separate M17 replay checks its superseded segmented transition.
    prior=segmented.generate(d)
    require(sha(prior)==BASE_PROOF,"prior proof did not regenerate")
    old=segmented.segmented_extract.extract(ROOT).encode()
    require(prior.count(old)==1,"ambiguous predecessor schedule")
    return prior.partition(old)[0]


def assemble(shared,scan):
    return b"\n".join([shared,scan,*[(ROOT/name).read_bytes() for name in MODEL],
        *[("#print axioms "+name).encode() for name in CHECKS],b""])


def generate(d):
    return assemble(inherited(d),extract.extract(ROOT).encode())


def verify(d,pin):
    shared=inherited(d)
    bundle={}
    profile=json.loads((ROOT/"delayed.json").read_bytes())
    specs=profile["profiles"]
    files,unit=clv.read_project(d)
    require(clv.contract(files,unit)==(d/"contract.lock").read_bytes(),"contract changed")
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        versions={**clv.tools(tmp),"wrapper_flags":mutex.CC}
        raw=files["unit.c"]
        erased=re.sub(rb"/\*@ contract [A-Za-z0-9_.]+; @\*/",b"",raw)
        pp,obj=clv.compile_unit(tmp,raw)
        require((pp,obj)==clv.compile_unit(tmp,erased),"worker annotations changed compilation")
        (tmp/"runtime").mkdir()
        for name in ("runtime/delayed_map.c","delayed_map.h","epoch_map.h","batch.h","cmap.h",
                     "runtime/dispatch.c","dispatch.h"):
            (tmp/name).write_bytes((ROOT/name).read_bytes())
        for name in ("runtime/delayed_map.c","delayed_map.h"):
            bundle[Path(name).name]=(tmp/name).read_bytes()
        scan=extract.extract(tmp).encode()
        bundle["Schedule.lean"]=scan
        bundle["Checked.lean"]=assemble(shared,scan)
        for mode,divs,flags,out,spec in zip(extract.MODES,extract.DIVISORS,extract.FLAGS,OBJECTS,specs,strict=True):
            require(spec==dict(name=mode,init=16*divs[0],copy=8*divs[1],object=out),"incorrect profile metadata")
            clv.run([clv.frontend.CLANG,*mutex.CC,*flags,"-c","runtime/delayed_map.c","-o",out],tmp)
            bundle[out]=(tmp/out).read_bytes()
        require(len({bundle[k] for k in OBJECTS})==3,"aliased profile binaries")
        clv.run([clv.frontend.CLANG,*mutex.CC,"-c","runtime/dispatch.c","-o","dispatch.o"],tmp)
        bundle["dispatch.o"]=(tmp/"dispatch.o").read_bytes()
        names=[line.removeprefix("#print axioms ").strip()
               for line in shared.decode().splitlines() if line.startswith("#print axioms ")]
        names=[k if "." in k else "Project."+k for k in names]
        require(len(names)==len(set(names))==213 and len(set(names+CHECKS))==213+len(CHECKS),"audit set")
        (tmp/"Checked.lean").write_bytes(bundle["Checked.lean"])
        output=clv.run([clv.LEAN,*clv.LEAN_FLAGS,"Checked.lean"],tmp,timeout=480)
        audit=mutex.audit(names+CHECKS,output)
    require(frozen(d)==pin,"source changed during verification")
    bundle["receipt.json"]=encode(dict(schema=1,verifier=pin,m17=M17,segmented_receipt=BASE_RECEIPT,
         prior_proof=BASE_PROOF,annotations_erased_object=sha(obj),extension=mutex.digests(ROOT,FILES),
         profile=profile,toolchain=versions,flags=mutex.CC,configuration_flags=extract.FLAGS,axioms=audit,
         extracted=["Mode","unitSize","initDiv","copyDiv","initStep","copyStep","initSteps","copySteps",
                    "beginInit","beginCopy","initStart","copyStart","initEnd","copyEnd","mirror"],
         publication_profile=incremental.PUBLISH,typed_profile=extract.NEW+extract.INHERITED,
         trusted=["typed frontend and interpretation of accepted C",
                  "correspondence of native buffers, SC events, allocator and shard lock transitions",
                  "compiler, ABI, allocator, pthreads, guard ownership and exclusive shutdown",
                  "native list handling, fallback, batches and dispatch integration"],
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
    print(a.command,"OK",len(CHECKS),"M18 checks",sha(bundle["receipt.json"]))


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError,KeyError,TypeError,IndexError,subprocess.TimeoutExpired) as exc:
        print("REJECTED",exc,file=sys.stderr)
        sys.exit(1)
