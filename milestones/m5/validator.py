#!/usr/bin/env python3
"""Extract both C implementations, check Lean, exercise objects and bind evidence."""
from bench import measure
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile

import frontend

ROOT = Path(__file__).resolve().parent
CC = os.environ.get("CLANG","clang-19")
LEAN = os.environ.get("LEAN","lean")
FLAGS = ["--target=x86_64-unknown-linux-gnu","-std=c17","-O3","-fno-lto","-ffreestanding",
         "-nostdlibinc","-pedantic-errors","-Werror","-Isrc"]
GFLAGS = ["-std=c17","-O2","-Wall","-Wextra","-Werror","-fno-lto","-Isrc"]
PINNED_HEADER = "dd80f31e9ff343c358adb1c2203e83115e7322c1f9351219dad7c678c1edeffb"
PINNED_ALLOCATOR = "ffac83aef199412b8e60ec00f65b2c96f89e6d5aeeb5a948a27bd6b2481e63e1"
FILES = ("Loops.lean","Ownership.lean","Layout.lean","Ring.lean","Flow.lean","History.lean")
FIELDS = ("mask","split","cutoff","release")
THEOREMS = ("candidate_api","incumbent_api","same_reply","same_history","teardown",
            "append_disjoint","read_advance","rounded","store_words","failure_preserves","missing_free","addr_safe","split_safe","copy_order","tail_advance")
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


def run(d,cmd,stage,timeout=60,module=None):
    env={k:v for k,v in os.environ.items() if k not in
         {"CPATH","C_INCLUDE_PATH","CPLUS_INCLUDE_PATH","LEAN_PATH","LEAN_SRC_PATH",
          "GCC_EXEC_PREFIX","CCC_OVERRIDE_OPTIONS","COMPILER_PATH"}}
    if module: env["LEAN_PATH"]=str(module.resolve())
    p=sp.run(cmd,cwd=d,env=env,text=True,capture_output=True,timeout=timeout)
    require(p.returncode==0,stage,(p.stderr or p.stdout).strip()[:5000] or f"exit {p.returncode}")
    return p.stdout


def prepare(d):
    (d/"src").mkdir()
    (d/"tests").mkdir()
    for name,want in [("src/ring.h",PINNED_HEADER),("src/allocator.c",PINNED_ALLOCATOR)]:
        data=(ROOT/name).read_bytes()
        require(sha(data)==want,"binding","changed trusted ABI or allocator: "+name)
        (d/name).write_bytes(data)
    for test in ("tests/native.c","tests/libc.c"):
        shutil.copyfile(ROOT/test,d/test)


def dump_ast(d,src):
    frontend.validate_source(src)
    (d/"src/ring.c").write_bytes(src)
    out=run(d,[CC,*FLAGS,"-Xclang","-ast-dump=json","-fsyntax-only","src/ring.c"],"clang")
    return json.loads(out)


def extract(d,src):
    # A fresh directory keeps the generated reference separate from the
    # candidate used for proof repair, object production and measurement.
    def reference(raw):
        with tempfile.TemporaryDirectory() as td:
            clean=Path(td)
            prepare(clean)
            return dump_ast(clean,raw)

    try:
        return frontend.extract(src,dump_ast(d,src),reference)
    except frontend.Rejected as e:
        raise Failed("unsupported",str(e)) from e


def term(values):
    require(set(values)==set(FIELDS),"unsupported","missing or extra parameter")
    for name in ("mask","split","release"):
        require(type(values[name]) is bool,"unsupported","invalid parameter: "+name)
    k=values["cutoff"]
    require(type(k) is int and (1<=k<=65536 if values["split"] else k==0),
            "unsupported","invalid split cutoff")
    return "⟨"+", ".join(str(values[k]).lower() for k in FIELDS)+"⟩"


WEAK = "fun i k _ => i ≤ k"
STRONG = "fun i k cap => i ≤ k ∧ k ≤ cap ∧ cap ≤ maxCap"


def core():
    return "\n".join((ROOT/"lean"/f).read_text() for f in FILES)


def challenge(base, values, invariant):
    require(invariant in (WEAK,STRONG),"invariant","unexpected invariant")
    s=(ROOT/"challenge.lean.in").read_text()
    return s.replace("@@incumbent@@",term(base)).replace("@@candidate@@",term(values)).replace(
        "@@invariant@@",invariant)


def compile_core(d):
    (d/"Core.lean").write_text(core())
    run(d,[LEAN,"-t0","-DwarningAsError=true","-o","Core.olean","Core.lean"],"core")
    return fingerprint(d/"Core.olean")


def prove(d,text,module=None):
    source=(("import Core" if module else core())+"\n"+text).encode()
    (d/"Checked.lean").write_bytes(source)
    out=run(d,[LEAN,"-t0","-DwarningAsError=true","Checked.lean"],"proof",module=module)
    audit={}
    for row in out.strip().splitlines():
        m=re.fullmatch(r"'RingProof\.(\w+)' depends on axioms:\s*\[([^\]]*)\]",row)
        require(m is not None,"audit","unrecognized audit output: "+row)
        items={k.strip() for k in m[2].split(",") if k.strip()}
        require(items<=AXIOMS,"audit","unexpected axiom: "+str(items-AXIOMS))
        audit[m[1]]=sorted(items)
    require(tuple(audit)==THEOREMS,"audit","missing theorem report")
    return audit


def compile_one(d,raw):
    src=d/"src/ring.c"
    src.write_bytes(raw)
    stem="ring.o"
    pre=run(d,[CC,*FLAGS,"-E","-P","src/ring.c"],"clang")
    run(d,[CC,*FLAGS,"-c","src/ring.c","-o",stem],"compile")
    symbols=run(d,["nm","-g","--defined-only",stem],"compile").splitlines()
    require(sorted(l.split()[-1] for l in symbols)==sorted(frontend.PUBLIC),
            "binding","incorrect symbols")
    ext=sorted(s.split()[-1] for s in run(d,["nm","-u",stem],"compile").splitlines())
    allow={"alloc32","release32"} | ({"memcpy"} if b"__builtin_memcpy" in raw else set())
    require(set(ext)<=allow,"binding","undeclared external dependency")
    erased,count=re.subn(rb"/\*@ contract [a-zA-Z0-9_.]+; @\*/",lambda m:b" "*len(m[0]),raw)
    require(count==6,"binding","expected six markers")
    src.write_bytes(erased)
    run(d,[CC,*FLAGS,"-c","src/ring.c","-o","erased.o"],"compile")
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
    instrument(d)
    measure.link(d/stem,d/"runner")
    result["runner"]=fingerprint(d/"runner")
    result["asan_ubsan"]=True
    result["leak_sanitizer"]=False
    return result


def instrument(d):
    flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all",
             "-fno-omit-frame-pointer","-O1"]
    run(d,[CC,*FLAGS,*flags,"-c","src/ring.c","-o","san.o"],"sanitizer")
    for test in ("native","libc"):
        extra = ["src/allocator.c"] if test=="libc" else []
        run(d,["gcc",*GFLAGS,*flags,"-no-pie","tests/"+test+".c","san.o",*extra,"-o","san"],"sanitizer")
        output = run(d,["env","ASAN_OPTIONS=detect_leaks=0","./san"],"sanitizer")
        require(json.loads(output)["status"]=="pass","sanitizer","failure")


def versions():
    with tempfile.TemporaryDirectory() as td:
        d=Path(td)
        tools = {}
        for name,binary in (("clang",CC),("lean",LEAN),("gcc","gcc"),("ld","ld"),
                            ("nm","nm"),("size","size")):
            tools[name]={"version":run(d,[binary,"--version"],"tools").splitlines()[0],
                         "digest":fingerprint(Path(shutil.which(binary)))}
    require("clang version 19." in tools["clang"]["version"] and
            "version 4.24.0," in tools["lean"]["version"],"tools","need Clang 19 and Lean 4.24.0")
    return tools
