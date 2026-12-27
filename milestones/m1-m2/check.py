#!/usr/bin/env python3
"""Check a pair of C kernels. The C and Lean identifiers are fixed by the profile."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile

from clv import AXIOMS, Rejected, require
from frontend import extract, validate_source, MARKER

ROOT = Path(__file__).resolve().parent
CC = os.getenv("CLANG", "clang-19")
LEAN = os.getenv("LEAN", "lean")
FLAGS = ["--target=x86_64-unknown-linux-gnu", "-std=c17", "-O3", "-mavx2",
         "-fno-lto", "-ffreestanding", "-nostdlibinc", "-pedantic-errors", "-Werror"]
GFLAGS = ["-std=c17", "-O2", "-fno-lto", "-Wall", "-Wextra", "-Werror"]
ARMS = ("scalar", "avx2")
THEOREMS = ("scalar_checked", "avx2_checked", "same_result")


def digest(b):
    return sha256(b).hexdigest()


def filehash(path):
    return digest(path.read_bytes())


def canonical(data):
    return (json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True)+"\n").encode()


def run(cmd, d, stage, timeout=60):
    env = {k:v for k,v in os.environ.items() if k not in
           {"LEAN_PATH", "LEAN_SRC_PATH", "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH",
            "GCC_EXEC_PREFIX", "CCC_OVERRIDE_OPTIONS", "COMPILER_PATH"}}
    p = sp.run(cmd, cwd=d, capture_output=True, text=True, env=env, timeout=timeout)
    require(p.returncode==0, (p.stderr or p.stdout).strip()[:8000] or
            f"{cmd[0]} exited {p.returncode}", stage)
    return p.stdout


def inputs(src=ROOT/"src"):
    return {v:(src/("sad_"+v+".c")).read_bytes() for v in ARMS}


def export(d, raw, v):
    validate_source(raw,v)
    name="sad_"+v
    (d/(name+".c")).write_bytes(raw)
    cmd=[CC,*FLAGS,"-Xclang","-ast-dump=json","-Xclang","-ast-dump-filter",
         "-Xclang",name,"-fsyntax-only",name+".c"]
    node=json.loads(run(cmd,d,"clang"))
    return extract(raw,node,v)


def kernel_term(f):
    # All values are translated from whitelisted Clang nodes. No C spelling
    # is interpolated into the proof file.
    v=f["vector"]
    vec="none"
    if v is not None:
        require(len(v["order"])==4 and all(0 <= r < 4 for r in v["order"]),
                "lane not in [0,4)")
        vec="some ⟨%d, %d, ⟨%s⟩⟩" % (v["limit"],v["step"],", ".join(map(str,v["order"])))
    w=f["suffix"]
    suffix="none" if w is None else "some ⟨%d, %d⟩" % (w["limit"],w["step"])
    return "⟨%s, %d, %d, %s, %s, %s⟩" % (f["byte"],f["start"],f["scalar_step"],
                                      str(f["inclusive"]).lower(),vec,suffix)


def render(terms):
    files=("Byte.lean","Loops.lean","Checks.lean.in")
    text="\n".join((ROOT/"lean"/f).read_text() for f in files)
    for v in ARMS:
        text=text.replace("@@"+v+"@@",kernel_term(terms[v]))
    return text.encode()


def prove(d, text):
    (d/"Checked.lean").write_bytes(text)
    result=run([LEAN,"-t0","-DwarningAsError=true","Checked.lean"],d,"proof")
    audit={}
    for line in result.strip().splitlines():
        m=re.fullmatch(r"'Sad\.(\w+)' depends on axioms:\s*\[([^\]]*)\]",line)
        require(m is not None,"unexpected Lean output: "+line,"audit")
        names={a.strip() for a in m[2].split(",") if a.strip()}
        require(names<=AXIOMS, "unapproved axiom", "audit")
        audit[m[1]]=sorted(names)
    require(tuple(audit)==THEOREMS, "missing theorem audit", "audit")
    return audit


def target_ok(flags):
    return {"avx","avx2"}.issubset(set(flags.split()))


def build_one(d,v,raw):
    path="sad_"+v+".c"
    fp=d/path
    require(fp.read_bytes()==raw,"C input changed","binding")
    pre=run([CC,*FLAGS,"-E","-P",path],d,"preprocess")
    obj=v+".o"
    run([CC,*FLAGS,"-c",path,"-o",obj],d,"build")
    require(not run(["nm","-u",obj],d,"build").strip(),"unexpected external symbol","build")
    emitted=run(["nm","-g","--defined-only",obj],d,"build").strip().split()
    require(len(emitted)==3 and emitted[1:]==["T","sad_"+v],"wrong export","build")
    fp.write_bytes(raw.replace(MARKER.encode(),b" "*len(MARKER)))
    run([CC,*FLAGS,"-c",path,"-o","erased.o"],d,"build")
    fp.write_bytes(raw)
    require((d/"erased.o").read_bytes()==(d/obj).read_bytes(),"annotation changed object","build")
    return {"source":digest(raw),"preprocessed":digest(pre.encode()),
            "object":filehash(d/obj),"annotation_erasure_identical":True}


def validate_replay(folder, meta, text):
    require((folder/"Checked.lean").read_bytes()==text,"proof file differs from regeneration","binding")
    require((folder/"report.json").read_bytes()==canonical(meta),"evidence or input mismatch","binding")


def verify(sources, dest=None, replay=None, timing=None):
    with tempfile.TemporaryDirectory() as td:
        d=Path(td)
        lv=run([LEAN,"--version"],d,"toolchain").splitlines()[0]
        cv=run([CC,"--version"],d,"toolchain").splitlines()[0]
        require("clang version 19." in cv and "version 4.24.0," in lv,
                "expected Clang 19 and Lean 4.24.0","toolchain")
        terms={v:export(d,sources[v],v) for v in ARMS}
        text=render(terms)
        if replay is not None:
            require(text==(replay/"Checked.lean").read_bytes(),"stale extracted theorem","binding")
        audit=prove(d,text)
        kernels={v:build_one(d,v,sources[v]) for v in ARMS}
        require(target_ok(Path("/proc/cpuinfo").read_text()),
                "This benchmark target requires OS-enabled AVX2.","target")
        shutil.copyfile(ROOT/"tests/native.c",d/"native.c")
        gcc=run(["gcc","--version"],d,"toolchain").splitlines()[0]
        run(["gcc",*GFLAGS,"native.c","scalar.o","avx2.o","-o","test"],d,"build")
        native=json.loads(run(["./test"],d,"native"))
        require(native["status"]=="pass","native test failed","native")
        fingerprints={name:filehash(ROOT/name) for name in
                      ["check.py","clv.py","frontend.py","tests/native.c","lean/Byte.lean",
                       "lean/Loops.lean","lean/Checks.lean.in"]}
        meta=dict(schema=1,profile="Sad.exact_v1",target="x86_64-linux-gnu AVX2",
                  clang=cv,lean=lv,flags=FLAGS,terms=terms,kernels=kernels,proof=digest(text),
                  axioms=audit,files=fingerprints,native=native,test_executable=filehash(d/"test"),
                  test_compiler=gcc,test_flags=GFLAGS,compiler_trusted=True)
        if replay is not None:
            validate_replay(replay,meta,text)
        if dest is not None:
            dest.mkdir(parents=True,exist_ok=False)
            (dest/"Checked.lean").write_bytes(text)
            (dest/"report.json").write_bytes(canonical(meta))
        print("PASS  Lean checked both source models and equality for all uint32_t lengths.")
        print("PASS  Object identity after annotation erasure. Native cases per kernel:",
              native["cases_per_kernel"],flush=True)
        if timing is not None:
            run([sys.executable,str(ROOT/"bench/run.py"),"--scalar",str(d/"scalar.o"),
                 "--avx2",str(d/"avx2.o"),"--out",str(timing.resolve())],d,"benchmark",300)
            check_timing(meta,timing)
        return meta


def check_timing(meta,folder):
    man=json.loads((folder/"manifest.json").read_bytes())
    require({v:meta["kernels"][v]["object"] for v in ARMS}==man["object_sha256"],
            "benchmark used different objects","binding")
    print(run([sys.executable,str(ROOT/"bench/run.py"),"--replay",str(folder.resolve())],
              ROOT,"timing replay"),end="")


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode",choices=("verify","replay","benchmark"))
    cli.add_argument("--out",type=Path,help="new directory for verify or benchmark")
    cli.add_argument("--src",type=Path,default=ROOT/"src")
    cli.add_argument("--evidence",type=Path,help="existing directory for replay")
    a=cli.parse_args()
    if a.mode=="replay":
        if a.out is not None: cli.error("--out cannot be used for replay")
        folder=a.evidence or ROOT/"evidence"
        meta=verify(inputs(a.src),replay=folder)
        for run_dir in sorted(folder.glob("timing*")):
            if run_dir.is_dir(): check_timing(meta,run_dir)
    else:
        if a.evidence is not None:cli.error("use --evidence only for replay")
        if a.mode=="benchmark" and not a.out:cli.error("benchmark requires --out")
        verify(inputs(a.src),dest=a.out,timing=a.out/"timing" if a.mode=="benchmark" else None)


if __name__=="__main__":
    try:
        main()
    except Rejected as e:
        sys.exit(f"{e.stage.upper()}: {e}")
    except (OSError, ValueError, KeyError, sp.TimeoutExpired) as e:
        sys.exit(f"ERROR: {e}")
