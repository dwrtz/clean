#!/usr/bin/env python3
"""Extract both C implementations, check Lean, exercise objects and bind evidence."""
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

import frontend

ROOT = Path(__file__).resolve().parent
CC = os.environ.get("CLANG","clang-19")
LEAN = os.environ.get("LEAN","lean")
FLAGS = ["--target=x86_64-unknown-linux-gnu","-std=c17","-O3","-fno-lto","-ffreestanding",
         "-nostdlibinc","-pedantic-errors","-Werror","-Isrc"]
GFLAGS = ["-std=c17","-O2","-Wall","-Wextra","-Werror","-fno-lto","-Isrc"]
PINNED_HEADER = "087f9cf7fc9a85b001752f445f1442f4e3dc72906e6fe1ae8f5bceb3a1a48ccc"
PINNED_ALLOCATOR = "6f23d49988e179d1f5e29efa136ed3eab55fc3253172c9d598fe78992055da73"
UNITS = ("loop","bulk")
FILES = ("Loops.lean","Ownership.lean","Operations.lean","Stack.lean","History.lean","Checks.lean.in")
FIELDS = ("init_len","init_cap","destroy_frees","reserve_frees","copy_step","fill_step",
          "oom_success","initial","factor","pop_empty","bulk","early","tail","refuse")
THEOREMS = ("loop_checked","bulk_checked","same_reply","same_history","teardown",
            "failure_preserves","no_memory","oversized_push","pop_lifo","missing_free_leaks",
            "second_free_rejected","failed_grow_example","simultaneous_payload",
            "early_free_loses_owner","uninitialized_read","false_only_violates_push","peak_payload")
AXIOMS = {"Classical.choice","Quot.sound","propext"}


class Failed(Exception):
    def __init__(self,stage,reason):
        self.stage=stage
        super().__init__(reason)


def require(ok,stage,why):
    if not ok:
        raise Failed(stage,why)


def encode(x):
    return (json.dumps(x,indent=2,sort_keys=True)+"\n").encode()


def sha(b):
    return sha256(b).hexdigest()


def fingerprint(path):
    return sha(path.read_bytes())


def run(d,cmd,stage,timeout=60):
    env={k:v for k,v in os.environ.items() if k not in
         {"CPATH","C_INCLUDE_PATH","CPLUS_INCLUDE_PATH","LEAN_PATH","LEAN_SRC_PATH",
          "GCC_EXEC_PREFIX","CCC_OVERRIDE_OPTIONS","COMPILER_PATH"}}
    p=sp.run(cmd,cwd=d,env=env,text=True,capture_output=True,timeout=timeout)
    require(p.returncode==0,stage,(p.stderr or p.stdout).strip()[:5000] or f"exit {p.returncode}")
    return p.stdout


def sources(root=ROOT):
    return {"loop":(root/"src/vec.c").read_bytes(),"bulk":(root/"bulk/vec.c").read_bytes()}


def prepare(d):
    (d/"src").mkdir()
    (d/"tests").mkdir()
    for name,want in [("src/vec.h",PINNED_HEADER),("src/allocator.c",PINNED_ALLOCATOR)]:
        data=(ROOT/name).read_bytes()
        require(sha(data)==want,"binding","changed trusted ABI or allocator: "+name)
        (d/name).write_bytes(data)
    for test in ("tests/native.c","tests/libc.c"):
        shutil.copyfile(ROOT/test,d/test)


def extract(d,src):
    try:
        frontend.validate_source(src)
        (d/"src/vec.c").write_bytes(src)
        out=run(d,[CC,*FLAGS,"-Xclang","-ast-dump=json","-fsyntax-only","src/vec.c"],"clang")
        return frontend.extract(src,json.loads(out))
    except frontend.Rejected as e:
        raise Failed("unsupported",str(e)) from e


def term(values):
    require(set(values)==set(FIELDS),"unsupported","missing or extra parameter")
    for name,value in values.items():
        boolean=name in {"oom_success","pop_empty","bulk","early","tail","refuse"}
        require((type(value) is bool if boolean else type(value) is int and 0<=value<2**64),
                "unsupported","invalid parameter: "+name)
    return "⟨"+", ".join(str(values[k]).lower() for k in FIELDS)+"⟩"


def render(terms):
    code="\n".join((ROOT/"lean"/f).read_text() for f in FILES)
    for u in UNITS:
        require(terms[u]["bulk"]==(u=="bulk"),"unsupported","unexpected implementation in "+u)
        code=code.replace("@@"+u+"@@",term(terms[u]))
    return code.encode()


def prove(d,text):
    (d/"Checked.lean").write_bytes(text)
    out=run(d,[LEAN,"-t0","-DwarningAsError=true","Checked.lean"],"proof")
    audit={}
    for row in out.strip().splitlines():
        m=re.fullmatch(r"'Vec\.(\w+)' depends on axioms:\s*\[([^\]]*)\]",row)
        require(m is not None,"audit","unrecognized audit output: "+row)
        items={k.strip() for k in m[2].split(",") if k.strip()}
        require(items<=AXIOMS,"audit","unexpected axiom: "+str(items-AXIOMS))
        audit[m[1]]=sorted(items)
    require(tuple(audit)==THEOREMS,"audit","missing theorem report")
    return audit


def compile_one(d,u,raw):
    src=d/"src/vec.c"
    src.write_bytes(raw)
    stem=u+".o"
    pre=run(d,[CC,*FLAGS,"-E","-P","src/vec.c"],"clang")
    run(d,[CC,*FLAGS,"-c","src/vec.c","-o",stem],"compile")
    symbols=run(d,["nm","-g","--defined-only",stem],"compile").splitlines()
    require(sorted(l.split()[-1] for l in symbols)==sorted(frontend.PUBLIC),
            "binding","incorrect symbols")
    ext=sorted(s.split()[-1] for s in run(d,["nm","-u",stem],"compile").splitlines())
    allow={"alloc32","release32"} | ({"memcpy"} if u=="bulk" else set())
    require(set(ext)<=allow,"binding","undeclared external dependency")
    erased,count=re.subn(rb"/\*@ contract [a-zA-Z0-9_.]+; @\*/",lambda m:b" "*len(m[0]),raw)
    require(count==6,"binding","expected six markers")
    src.write_bytes(erased)
    run(d,[CC,*FLAGS,"-c","src/vec.c","-o","erased.o"],"compile")
    require((d/stem).read_bytes()==(d/"erased.o").read_bytes(),"binding","annotation erasure mismatch")
    src.write_bytes(raw)
    sizes=run(d,["size","-A",stem],"compile").splitlines()
    result=dict(source=sha(raw),preprocessed=sha(pre.encode()),object=fingerprint(d/stem),
                externals=ext,annotation_erasure_identical=True,
                text_bytes=sum(int(row.split()[1]) for row in sizes if row.startswith(".text")))
    for test in ("native","libc"):
        bridge=["src/allocator.c"] if test=="libc" else []
        run(d,["gcc",*GFLAGS,"tests/"+test+".c",stem,*bridge,"-o",test],"compile")
        result[test]=json.loads(run(d,["./"+test],"native"))
        result[test+"_binary"]=fingerprint(d/test)
        require(result[test]["status"]=="pass","native","bad test result")
    return result


def validate_replay(ev,info,text):
    require((ev/"Checked.lean").read_bytes()==text,"binding","stale proof")
    require((ev/"report.json").read_bytes()==encode(info),"binding","manifest or artifact changed")


def check_timing(info,folder):
    m=json.loads((folder/"manifest.json").read_bytes())
    require(m["object_sha256"]=={u:info["implementations"][u]["object"] for u in UNITS},
            "binding","measurements use different objects")
    for path in ("src/vec.h","src/allocator.c","bench/timing.c"):
        require(m["source_sha256"][Path(path).name]==fingerprint(ROOT/path),"binding","timing source changed")
    print(run(ROOT,[sys.executable,"-B","bench/run.py","--replay",str(folder.resolve())],"timing replay"))


def verify(sources,dest=None,replay=None,benchmark=False):
    with tempfile.TemporaryDirectory() as td:
        d=Path(td)
        prepare(d)
        cc=run(d,[CC,"--version"],"tools").splitlines()[0]
        lv=run(d,[LEAN,"--version"],"tools").splitlines()[0]
        gcc=run(d,["gcc","--version"],"tools").splitlines()[0]
        require("clang version 19." in cc and "version 4.24.0," in lv,"tools","Clang 19 and Lean 4.24.0 required")
        terms={u:extract(d,sources[u]) for u in UNITS}
        code=render(terms)
        if replay:
            require((replay/"Checked.lean").read_bytes()==code,"binding","stale proof before replay")
        axioms=prove(d,code)
        print("PASS  Lean checked the six-operation contract and finite histories for both models.",flush=True)
        bodies={u:compile_one(d,u,sources[u]) for u in UNITS}
        require(bodies["loop"]["native"]==bodies["bulk"]["native"],"native","different trace results")
        parts=["check.py","frontend.py","src/vec.h","src/allocator.c","tests/native.c","tests/libc.c"]
        info=dict(schema=1,profile="Vec.v1",compiler=cc,lean=lv,test_compiler=gcc,flags=FLAGS,
                  test_flags=GFLAGS,files={f:fingerprint(ROOT/f) for f in parts+["lean/"+v for v in FILES]},
                  proof=sha(code),terms=terms,axioms=axioms,implementations=bodies,
                  assumptions=["valid exclusive vector header, backing store and nonaliasing output",
                               "successful external allocation is fresh, aligned and large enough",
                               "release consumes the live base pointer, memcpy obeys its contract",
                               "trusted Clang AST, Python lowering, model, native compilation and runtime"])
        if replay:
            validate_replay(replay,info,code)
        print("PASS  Tested both optimized objects with injected failures and separately with libc.",flush=True)
        print(json.dumps(bodies["loop"]["native"],sort_keys=True),flush=True)
        if dest:
            dest.mkdir(parents=True,exist_ok=False)
            (dest/"Checked.lean").write_bytes(code)
            (dest/"report.json").write_bytes(encode(info))
        if benchmark:
            run(ROOT,[sys.executable,"-B","bench/run.py","--loop",str(d/"loop.o"),
                       "--bulk",str(d/"bulk.o"),"--out",str(dest.resolve()/"timing")],"timing",150)
            check_timing(info,dest/"timing")
        if replay:
            for trial in sorted(replay.glob("timing*")):
                if trial.is_dir():
                    check_timing(info,trial)
        return info


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode",choices=["verify","replay","benchmark"])
    cli.add_argument("--out",type=Path)
    cli.add_argument("--evidence",type=Path)
    cli.add_argument("--root",type=Path,default=ROOT,help="tree with src/vec.c and bulk/vec.c, using fixed trusted header")
    a=cli.parse_args()
    if a.mode=="replay":
        if a.out: cli.error("--out requires verify or benchmark")
        verify(sources(a.root),replay=a.evidence or ROOT/"evidence")
    else:
        if a.evidence: cli.error("--evidence requires replay")
        if a.mode=="benchmark" and not a.out: cli.error("benchmark requires a fresh --out directory")
        verify(sources(a.root),dest=a.out,benchmark=a.mode=="benchmark")


if __name__=="__main__":
    try:
        main()
    except Failed as e:
        sys.exit(f"{e.stage}: {e}")
    except (OSError, ValueError, KeyError, sp.TimeoutExpired) as e:
        sys.exit(f"error: {e}")
