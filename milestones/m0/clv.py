#!/usr/bin/env python3
"""M0. Check a narrow C17 expression profile using Clang 19 and Lean 4.24."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CC = os.environ.get("CLANG", "clang-19")
LEAN = os.environ.get("LEAN", "lean")
FLAGS = ["--target=x86_64-unknown-linux-gnu", "-std=c17", "-O3", "-fno-lto",
         "-nostdinc", "-pedantic-errors", "-Werror"]
BYTE, INT = "unsigned char", "int"
MARKER = "/*@ contract Byte.distance; @*/"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
OPS = {"-":"sub", "+":"add", "<":"lt", ">=":"ge", ">":"gt", "<=":"le"}


class Rejected(Exception):
    def __init__(self, stage, message):
        super().__init__(message)
        self.stage = stage


def require(ok, msg, stage="unsupported"):
    if not ok:
        raise Rejected(stage, msg)


def run(cmd, cwd, stage):
    p = sp.run(cmd, cwd=cwd, stdout=sp.PIPE, stderr=sp.PIPE,
               text=True, timeout=45, env={k:v for k,v in os.environ.items()
                                         if k not in {"LEAN_PATH","LEAN_SRC_PATH","CPATH","C_INCLUDE_PATH"}})
    require(p.returncode == 0, (p.stdout + p.stderr).strip() or
            f"{cmd[0]} exited {p.returncode}", stage)
    return p.stdout


def ctype(n):
    return n.get("type", {}).get("qualType")


def children(n, count):
    inner = n.get("inner", [])
    require(len(inner) == count, f"expected {count} children of {n['kind']}")
    return inner


def lower(n, refs, depth=0):
    """Only closed constructor names and range-checked numbers enter Lean source."""
    require(depth < 32, "expression too deep")
    kind, ty = n["kind"], ctype(n)
    require(ty in (BYTE, INT), f"unmodeled type {ty} in {kind}")
    def rec(t):
        return lower(t, refs, depth + 1)
    if kind == "DeclRefExpr":
        children(n, 0)
        bound = refs.get(n["referencedDecl"]["id"])
        require(bound is not None and bound[0] == ty, "unbound reference or type change")
        return bound[1]
    if kind in {"ParenExpr", "ImplicitCastExpr", "CStyleCastExpr"}:
        x, = children(n, 1)
        src = ctype(x)
        if kind == "ParenExpr":
            require(ty == src, "type-changing parentheses")
        else:
            cast = n.get("castKind")
            require((cast == "IntegralCast" and src == BYTE and ty == INT)
                    or (cast == "LValueToRValue" and kind == "ImplicitCastExpr" and ty == src)
                    or (cast == "NoOp" and ty == src),
                    f"unsupported {cast} from {src} to {ty}")
        return rec(x)
    require(ty == INT, f"expected signed int for {kind}")
    if kind == "IntegerLiteral":
        children(n, 0)
        v = int(n["value"])
        require(0 <= v <= 2147483647, "literal out of profile")
        return f"(.lit {v})"
    if kind == "UnaryOperator" and n.get("opcode") == "-":
        x, = children(n, 1)
        require(ctype(x) == INT, "negation operand must be int")
        return f"(.neg {rec(x)})"
    if kind == "BinaryOperator" and n.get("opcode") in OPS:
        x, y = children(n, 2)
        require(ctype(x) == ctype(y) == INT, "operands must be promoted to int")
        return f"(.{OPS[n['opcode']]} {rec(x)} {rec(y)})"
    if kind == "ConditionalOperator":
        c, x, y = children(n, 3)
        require(all(ctype(t) == INT for t in [c,x,y]), "conditional requires int operands")
        return f"(.choose {rec(c)} {rec(x)} {rec(y)})"
    raise Rejected("unsupported", f"{kind} {n.get('opcode','')} outside expression profile")


def extract(ast):
    require(ast["kind"] == "TranslationUnitDecl", "invalid translation unit")
    explicit = [d for d in ast["inner"] if not (d.get("isImplicit") and d["kind"] == "TypedefDecl")]
    require(len(explicit) == 1, "expected exactly one top-level declaration")
    fn = explicit[0]
    require(fn["kind"] == "FunctionDecl" and fn["name"] == "byte_distance"
            and fn.get("mangledName") == "byte_distance"
            and ctype(fn) == "int (unsigned char, unsigned char)"
            and not fn.get("storageClass") and not fn.get("inline"), "ABI mismatch")
    x, y, body = children(fn, 3)
    require(all(p["kind"] == "ParmVarDecl" and ctype(p) == BYTE and not p.get("inner")
                for p in (x,y)), "expected two byte parameters")
    require(body["kind"] == "CompoundStmt", "body missing")
    refs = {x["id"]:(BYTE,".a"), y["id"]:(BYTE,".b")}
    stmts = body.get("inner", [])
    require(len(stmts) in (1,2) and stmts[-1]["kind"] == "ReturnStmt",
            "expected one return, optionally preceded by one local")
    initial = "(.lit 0)"
    if len(stmts) == 2:
        require(stmts[0]["kind"] == "DeclStmt", "only a local may precede the return")
        var, = children(stmts[0], 1)
        require(var["kind"]=="VarDecl" and ctype(var)==INT and var.get("init")=="c"
                and not var.get("storageClass"), "expected one initialized int")
        rhs, = children(var, 1)
        require(ctype(rhs) == INT, "bad initializer")
        initial = lower(rhs, refs)
        refs[var["id"]] = (INT, ".localD")
    ret, = children(stmts[-1], 1)
    require(ctype(ret)==INT, "bad return type")
    return f"⟨{initial}, {lower(ret,refs)}⟩"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verify(path, dest=None, replay=None):
    raw = Path(path).read_bytes()
    require(len(raw) <= 4096 and raw.isascii(), "only ASCII input up to 4096 bytes")
    src = raw.decode("ascii").lstrip()
    require(src.startswith(MARKER), "missing or changed public contract", "contract")
    tail = src[len(MARKER):]
    require(re.fullmatch(r"[a-zA-Z0-9_\s(){}?,;:=+<>-]+",tail)
            and "__" not in tail and "_Pragma" not in tail and "??" not in tail,
            "directives, special spellings and additional comments are excluded")
    model = (ROOT/"lean/Model.lean").read_bytes()
    proof = (ROOT/"lean/Check.lean.in").read_text()
    oracle = (ROOT/"oracle.c").read_bytes()
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        cc = run([CC,"--version"],d,"toolchain").splitlines()[0]
        lv = run([LEAN,"--version"],d,"toolchain").splitlines()[0]
        require("clang version 19." in cc and "version 4.24.0," in lv,
                f"requires Clang 19 and Lean 4.24.0, got {cc}, {lv}", "toolchain")
        (d/"input.c").write_bytes(raw)
        tree = run([CC,*FLAGS,"-fsyntax-only","-Xclang","-ast-dump=json","input.c"], d, "clang")
        require('"expansionLoc"' not in tree, "macro expansion")
        expr = extract(json.loads(tree))
        text = model + b"\n" + proof.replace("@@BODY@@",expr).encode()
        (d/"Checked.lean").write_bytes(text)
        info = dict(schema=1, profile="byte-distance-v1", clang=cc, lean=lv,
                    flags=FLAGS, source=digest(raw), model=digest(model), checked=digest(text),
                    driver=digest(Path(__file__).read_bytes()), oracle=digest(oracle), body=expr)
        if replay is not None:
            saved = json.loads((Path(replay)/"report.json").read_text())
            require(all(saved.get(k)==v for k,v in info.items()) and
                    (Path(replay)/"Checked.lean").read_bytes()==text, "stale inputs or theorem", "binding")
        result = run([LEAN,"-t0","-DwarningAsError=true","Checked.lean"],d,"proof")
        match = re.fullmatch(r"'Byte.implementation_checked' depends on axioms:\s*\[([^\]]*)\]",result.strip())
        require(match is not None, "unexpected Lean audit output: "+result, "audit")
        ax = {a.strip() for a in match[1].split(",") if a.strip()}
        require(ax <= AXIOMS, "unapproved axiom", "audit")
        run([CC,*FLAGS,"-c","input.c","-o","input.o"],d,"build")
        (d/"oracle.c").write_bytes(oracle)
        run([CC,*FLAGS,"oracle.c","input.o","-o","test"],d,"build")
        run(["./test"],d,"native")
        info.update(axioms=sorted(ax), object=digest((d/"input.o").read_bytes()),
                    native_cases=65536, status="checked-model-and-tested-object")
        if replay is not None:
            require(info == saved, "evidence or object mismatch", "binding")
        if dest is not None:
            out = Path(dest)
            out.mkdir(parents=True, exist_ok=False)
            (out/"Checked.lean").write_bytes(text)
            (out/"report.json").write_text(json.dumps(info,indent=2)+"\n")
        return info


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("mode",choices=["verify","replay"])
    arg.add_argument("source",type=Path)
    arg.add_argument("--evidence",type=Path,help="fresh directory for verify, existing directory for replay")
    args = arg.parse_args()
    if args.mode=="replay" and args.evidence is None:
        arg.error("replay needs --evidence")
    try:
        info = verify(args.source, dest=args.evidence if args.mode=="verify" else None,
                      replay=args.evidence if args.mode=="replay" else None)
    except Rejected as e:
        print(f"{e.stage.upper()}: {e}",file=sys.stderr)
        return 1
    except (OSError,ValueError,KeyError,sp.TimeoutExpired) as e:
        print(f"ERROR: {e}",file=sys.stderr)
        return 2
    print("Extracted",info["body"])
    print("PASS   Lean theorem for byte distance and signed intermediate bounds")
    print("PASS   Clang -O3 object tested on all 65,536 byte pairs")
    print("TRUST  Clang extraction, this translator and model, Lean kernel and compilation")
    return 0


if __name__=="__main__":
    sys.exit(main())
