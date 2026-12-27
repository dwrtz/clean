"""Clang 19 C17 frontend for the scalar and heap profiles.

The source checks bind each contract to a single definition and exclude syntax
that can disappear from Clang's JSON, particularly array parameter bounds.
The AST walker admits each statement, conversion and operand explicitly.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

CLANG = os.environ.get("CLANG", "clang-19")
FLAGS = ["--target=x86_64-unknown-linux-gnu", "-std=c17", "-O3", "-fno-lto",
         "-ffreestanding", "-nostdlibinc", "-pedantic-errors", "-Werror",
         "-Werror=return-type"]
SZ = "size_t"
TYPES = {SZ: "u64", "size_t *": "rw", "const size_t *": "ro"}
ID = r"[A-Za-z_][A-Za-z0-9_]*"
MARKER = re.compile(r"/\*@ contract (" + ID + r"(?:\." + ID + r")*); @\*/\s*")
HEADER = re.compile(r"(size_t|bool)\s+(" + ID + r")\s*\(([a-zA-Z0-9_*,\s]+)\)\s*\{")
RECORD = re.compile(r"typedef\s+struct\s*\{([a-zA-Z0-9_*;\s]+)\}\s*(" + ID + r")\s*;")
HEAP_DECLS = """extern size_t *cl_alloc(size_t);
extern void cl_free(size_t *);
extern void cl_copy(size_t *, const size_t *, size_t);
"""
PTR = "size_t *"
PRIMITIVES = {
    "cl_alloc": (PTR, SZ),
    "cl_free": ("void", PTR),
    "cl_copy": ("void", PTR, "const size_t *", SZ),
}
EXTERNS = re.compile("".join(re.escape(line) + r"\r?\n" for line in HEAP_DECLS.splitlines()))


class Rejected(ValueError):
    def __init__(self, at, message):
        self.at = at
        super().__init__(f"byte {at}: {message}")


def point(n):
    p = n.get("range", {}).get("begin", {})
    return p.get("expansionLoc", p)


def at(n):
    return point(n).get("offset", 0)


def require(ok, where, message):
    if not ok:
        raise Rejected(where if isinstance(where, int) else at(where), message)


def source_profile(raw):
    require(isinstance(raw, bytes) and raw.isascii() and len(raw) <= 65536, 0,
            "expected ASCII C source of at most 64 KiB")
    s = raw.decode("ascii")
    include = re.match(r"\s*#include[ \t]+<stddef\.h>[ \t]*\r?\n"
                       r"\s*#include[ \t]+<stdbool\.h>[ \t]*\r?\n\s*", s)
    require(include, 0, "expected stddef.h followed by stdbool.h")
    cursor = include.end()
    bad = re.compile(r"__|_Pragma|//|/\*(?!@ contract )|[^a-zA-Z0-9_\s(){};,*+%/<>!=&|.\[\]@-]")
    hit = bad.search(s, cursor)
    if hit:
        raise Rejected(hit.start(), "unexpected directive, comment or special token")
    externs = EXTERNS.match(s, cursor)
    if externs:
        cursor = re.compile(r"\s*").match(s, externs.end()).end()
    record = RECORD.match(s, cursor)
    require(not externs or record, cursor, "heap profile requires an anonymous record typedef")
    if record:
        cursor = record.end()
    definitions = []
    labels = set()
    while True:
        cursor = re.compile(r"\s*").match(s, cursor).end()
        if cursor == len(s):
            break
        marker = MARKER.match(s, cursor)
        require(marker, cursor, "expected /*@ contract Name.id; @*/")
        require(marker[1] not in labels, cursor, "duplicate contract "+marker[1])
        labels.add(marker[1])
        start = marker.end()
        head = HEADER.match(s, start)
        require(head, start, "expected plain function definition with named parameters or void")
        cursor = head.end()
        depth = 1
        while depth and cursor < len(s):
            if s.startswith("/*", cursor):
                raise Rejected(cursor, "misplaced contract")
            depth += (s[cursor] == "{") - (s[cursor] == "}")
            cursor += 1
        require(depth == 0, start, "unterminated function")
        definitions.append((marker[1], head, cursor-1))
    require(definitions, cursor, "expected a function")
    return s, record, definitions, externs


def ty(n):
    return re.sub(r"\b_Bool\b", "bool", n.get("type", {}).get("qualType", ""))


def node(n, kind, t=None, arity=None, **attrs):
    children = n.get("inner", [])
    require(n.get("kind") == kind and (t is None or ty(n) == t)
            and (arity is None or len(children) == arity)
            and all(n.get(k) == v for k,v in attrs.items()), n,
            f"expected {kind} {t or ''} {attrs}, saw {n.get('kind')} {ty(n)} {n.get('opcode','')}")
    return children


def one(n, kind, t=None, **attrs):
    return node(n, kind, t, 1, **attrs)[0]


def unparen(n):
    while n["kind"] == "ParenExpr":
        n = one(n, "ParenExpr")
    return n


def spelled(s, n):
    pos = point(n)
    return s[pos["offset"]:pos["offset"]+pos["tokLen"]]


def walk(n):
    yield n
    for c in n.get("inner", []):
        yield from walk(c)


def returns(body):
    # As in the independent IR checker, a loop can run zero times.
    return any(s["op"] == "return" or
               (s["op"] == "if" and returns(s["yes"]) and returns(s["no"])) for s in body)


class Reader:
    schema = 1

    def __init__(self, source):
        self.source = source
        self.types = TYPES.copy()
        self.fields = {}

    def record(self, header, struct, alias):
        name = header[2]
        fields = node(struct, "RecordDecl", tagUsed="struct", completeDefinition=True)
        require(fields and not struct.get("name"), struct, "expected nonempty anonymous struct")
        tag = one(alias, "TypedefDecl", "struct "+name, name=name)
        record = one(tag, "ElaboratedType", "struct "+name)
        node(record, "RecordType", name, 0)
        require(tag["ownedTagDecl"]["id"] == record["decl"]["id"] == struct["id"]
                and at(alias) == header.start(), alias, "wrong record identity")
        result = []
        for f in fields:
            node(f, "FieldDecl", arity=0)
            require(ty(f) in TYPES and not f.get("isBitfield"), f, "unsupported record field")
            self.fields[f["name"]] = f
            result.append({"name":f["name"], "type":TYPES[ty(f)]})
        self.types[name+" *"] = "record"
        return dict(name=name, fields=result)

    def function(self, n, contract, head, end):
        result, name, args = head.groups()
        self.ret = "bool" if result == "bool" else "u64"
        self.vars = {}
        self.locals = []
        require(at(n) == head.start() and n["range"]["end"]["offset"] == end, n,
                "definition does not span its annotated source")
        kids = node(n, "FunctionDecl", name=name, mangledName=name)
        require(kids and not n.get("storageClass") and not n.get("inline")
                and not n.get("previousDecl") and not n.get("variadic"), n, "unsupported linkage")
        params = []
        for p in kids[:-1]:
            node(p, "ParmVarDecl", arity=0)
            require(p.get("name") and ty(p) in self.types and not p.get("storageClass"),
                    p, "expected a named parameter of an admitted type")
            self.bind(p)
            params.append(dict(name=p["name"], type=self.types[ty(p)]))
        sig = ", ".join(ty(p) for p in kids[:-1]) or "void"
        require(ty(n) == f"{result} ({sig})" and (params or args.strip() == "void"),
                n, "unexpected function signature")
        statements = node(kids[-1], "CompoundStmt")
        body = [self.statement(x) for x in statements]
        require(returns(body), end, "function may fall through")
        return dict(name=name, contract=contract, ret=self.ret, params=params,
                    locals=self.locals, body=body)

    def bind(self, n):
        require(n["name"] not in self.vars, n, "shadowed or repeated variable "+n["name"])
        self.vars[n["name"]] = n

    def reference(self, n):
        n = unparen(n)
        node(n, "DeclRefExpr", arity=0, valueCategory="lvalue")
        d = n["referencedDecl"]
        bound = self.vars.get(d["name"])
        require(bound and bound["id"] == d["id"] and ty(n) == ty(d) == ty(bound)
                and d["kind"] == bound["kind"], n, "unexpected binding for "+d["name"])
        return d["name"]

    def named(self, n):
        n = unparen(n)
        if n["kind"] == "DeclRefExpr":
            return self.reference(n)
        base = one(n, "MemberExpr", isArrow=True, valueCategory="lvalue")
        f = self.fields.get(n["name"])
        require(f and f["id"] == n["referencedMemberDecl"] and ty(n) == ty(f), n,
                "unknown record member")
        base = unparen(base)
        require(self.types.get(ty(base)) == "record", base, "expected record pointer")
        obj = one(base, "ImplicitCastExpr", castKind="LValueToRValue")
        return self.reference(obj)+"."+n["name"]

    def place(self, n, writing=False):
        n = unparen(n)
        if n["kind"] != "ArraySubscriptExpr":
            require(ty(n) == SZ, n, "expected a size_t variable or field")
            return dict(name=self.named(n))
        base,index = node(n, "ArraySubscriptExpr", arity=2, valueCategory="lvalue")
        mode = self.types.get(ty(base))
        require(mode in ("ro","rw") and ty(n) == ("const size_t" if mode=="ro" else SZ),
                n, "expected a direct size_t array access")
        require(not writing or mode == "rw", n, "write through const pointer")
        ptr = one(unparen(base), "ImplicitCastExpr", castKind="LValueToRValue")
        require(ty(ptr) == ty(base), base, "unexpected array pointer conversion")
        return dict(name=self.named(ptr), index=self.word(index))

    def word(self, n):
        n = unparen(n)
        info = dict(at=at(n), type="u64")
        if n["kind"] == "ImplicitCastExpr" and n.get("castKind") == "LValueToRValue":
            target = one(n, "ImplicitCastExpr", SZ)
            place = self.place(target)
            return dict(info, op="load" if "index" in place else "get", **place)
        if n["kind"] == "BinaryOperator":
            a,b = node(n, "BinaryOperator", SZ, 2)
            op = n["opcode"]
            require(op in ("+","-","*","/","%"), n, "unsupported arithmetic operator "+op)
            return dict(info, op=op, a=self.word(a), b=self.word(b))
        if n["kind"] == "ImplicitCastExpr":
            n = unparen(one(n, "ImplicitCastExpr", SZ, castKind="IntegralCast"))
        node(n, "IntegerLiteral", arity=0)
        text = spelled(self.source,n)
        require(ty(n) in ("int","long","unsigned int","unsigned long")
                and re.fullmatch(r"(?:0|[1-9][0-9]*)(?:[uU][lL]?|[lL][uU]?)?", text)
                and 0 <= int(n["value"]) < 2**64, n, "expected decimal size_t literal")
        return dict(info, op="lit", value=int(n["value"]))

    def boolean(self, n):
        n = unparen(n)
        info = dict(at=at(n), type="bool")
        if n["kind"] == "IntegerLiteral":
            node(n, "IntegerLiteral", "int", 0)
            text = spelled(self.source,n)
            require(text in ("true","false") and int(n["value"]) == (text=="true"), n,
                    "expected true or false")
            return dict(info, op="lit", value=text=="true")
        if n["kind"] == "UnaryOperator":
            a = one(n, "UnaryOperator", "int", opcode="!")
            return dict(info, op="!", a=self.boolean(a))
        a,b = node(n, "BinaryOperator", "int", 2)
        op = n["opcode"]
        if op in ("&&","||"):
            return dict(info, op=op, a=self.boolean(a), b=self.boolean(b))
        require(op in ("==","!=","<",">","<=",">="), n, "expected a comparison")
        return dict(info, op=op, a=self.word(a), b=self.word(b))

    def block(self,n):
        if n["kind"] == "CompoundStmt":
            return [self.statement(x) for x in node(n, "CompoundStmt")]
        return [self.statement(n)]

    def statement(self, n):
        pos = at(n)
        kind = n["kind"]
        if kind == "DeclStmt":
            local = one(n, "DeclStmt")
            init = one(local, "VarDecl", SZ, init="c")
            require(not local.get("storageClass") and not local.get("tls"), local,
                    "expected automatic size_t local")
            value = self.word(init)
            self.bind(local)
            self.locals.append(local["name"])
            return dict(at=pos, op="set", name=local["name"], value=value)
        if kind == "BinaryOperator":
            lhs,rhs = node(n, "BinaryOperator", SZ, 2, opcode="=")
            place = self.place(lhs, writing=True)
            return dict(at=pos, op="store" if "index" in place else "set",
                        value=self.word(rhs), **place)
        if kind == "IfStmt":
            c,y,*tail = node(n, "IfStmt", arity=3 if n.get("hasElse") else 2)
            return dict(at=pos, op="if", cond=self.boolean(c), yes=self.block(y),
                        no=self.block(tail[0]) if tail else [])
        if kind == "WhileStmt":
            c,body = node(n, "WhileStmt", arity=2)
            return dict(at=pos, op="while", cond=self.boolean(c), body=self.block(body))
        if kind == "ReturnStmt":
            arg = one(n, "ReturnStmt")
            if self.ret == "bool":
                value = self.boolean(one(arg, "ImplicitCastExpr", "bool", castKind="IntegralToBoolean"))
            else:
                value = self.word(arg)
            return dict(at=pos, op="return", value=value)
        raise Rejected(pos, "unsupported statement "+kind)


class HeapReader(Reader):
    """One owner selects schema 2. Multiple owners select schema 3."""
    def __init__(self, source, declarations, externs):
        super().__init__(source)
        self.primitives = {}
        cursor = externs.start()
        for n, (name, (result, *params)) in zip(declarations, PRIMITIVES.items(), strict=True):
            sig = result + ("" if result.endswith("*") else " ") + "(" + ", ".join(params) + ")"
            args = node(n, "FunctionDecl", sig, len(params), name=name, mangledName=name,
                        storageClass="extern")
            require(at(n) == cursor and not n.get("previousDecl") and not n.get("variadic"),
                    n, "unexpected declaration of "+name)
            for p,t in zip(args, params):
                node(p, "ParmVarDecl", t, 0)
            self.primitives[name] = n
            cursor = source.index("\n", cursor) + 1

    def record(self, header, struct, alias):
        layout = super().record(header, struct, alias)
        fields = layout["fields"]
        owners = [f for f in fields if f["type"] == "rw"]
        require(owners and all(f["type"] in ("rw","u64") for f in fields),
                struct, "expected owned size_t pointers and only size_t scalar fields")
        self.schema = 2 if len(owners) == 1 else 3
        for field in owners:
            field["type"] = "owner"
        return layout

    def function(self, n, contract, head, end):
        self.ptrs = {}
        fn = super().function(n, contract, head, end)
        require(sum(p["type"] == "record" for p in fn["params"]) == 1,
                n, "expected exactly one record pointer parameter")
        fn["ptrs"] = [dict(name=k, type=v) for k,v in self.ptrs.items()]
        return fn

    def bind(self, n):
        require(n["name"] not in PRIMITIVES, n, "cannot shadow a heap primitive")
        super().bind(n)

    def call(self, n, name):
        result, *params = PRIMITIVES[name]
        fn, *args = node(n, "CallExpr", result, 1+len(params))
        expected = self.primitives[name]
        sig = ty(expected)
        ref = one(fn, "ImplicitCastExpr", sig.replace("(", "(*)(", 1),
                  castKind="FunctionToPointerDecay")
        node(ref, "DeclRefExpr", sig, 0)
        node(ref["referencedDecl"], "FunctionDecl", sig, name=name, id=expected["id"])
        return args

    def owner(self, n):
        node(unparen(n), "MemberExpr", PTR)
        return self.named(n)

    def pointer(self, n, mode):
        raw = one(unparen(n), "ImplicitCastExpr", PTR, castKind="LValueToRValue")
        if mode == "owner":
            return self.owner(raw)
        name = self.reference(raw)
        require(self.ptrs.get(name) == mode, raw, "expected "+mode+" pointer")
        return name

    def zero(self, n):
        lit = one(n, "ImplicitCastExpr", PTR, castKind="NullToPointer")
        node(lit, "IntegerLiteral", "int", 0, value="0")
        require(spelled(self.source, lit) == "0", lit, "expected literal 0 for null pointer")

    def place(self, n, writing=False):
        place = super().place(n, writing)
        require(not writing or self.ptrs.get(place["name"]) != "alias", n,
                "borrowed owner aliases permit reads only")
        return place

    def boolean(self, n):
        n = unparen(n)
        if n["kind"] == "BinaryOperator" and ty(n["inner"][0]) == PTR:
            lhs,rhs = node(n, "BinaryOperator", "int", 2)
            require(n["opcode"] in ("==","!="), n, "expected a fresh pointer null test")
            name = self.pointer(lhs,"fresh")
            self.zero(rhs)
            return dict(at=at(n), op="null" if n["opcode"] == "==" else "nonnull",
                        name=name, type="bool")
        return super().boolean(n)

    def statement(self, n):
        kind, pos = n["kind"], at(n)
        if kind == "DeclStmt":
            local = one(n, "DeclStmt")
            if ty(local) == PTR:
                init = one(local, "VarDecl", PTR, init="c")
                require(not local.get("storageClass") and not local.get("tls"), local,
                        "expected automatic pointer local")
                name = local["name"]
                if init["kind"] == "CallExpr":
                    size, = self.call(init, "cl_alloc")
                    stmt = dict(at=pos, op="alloc", name=name, size=self.word(size))
                    mode = "fresh"
                else:
                    stmt = dict(at=pos, op="borrow", name=name, src=self.pointer(init,"owner"))
                    mode = "alias"
                self.bind(local)
                self.ptrs[name] = mode
                return stmt
        if kind == "CallExpr":
            if len(n["inner"]) == 2:
                arg, = self.call(n, "cl_free")
                if self.schema == 3:
                    target = one(unparen(arg), "ImplicitCastExpr", PTR, castKind="LValueToRValue")
                    if unparen(target)["kind"] == "DeclRefExpr":
                        return dict(at=pos, op="discard", name=self.pointer(arg,"fresh"))
                return dict(at=pos, op="free", name=self.pointer(arg,"owner"))
            dst,src,size = self.call(n, "cl_copy")
            owner = one(src, "ImplicitCastExpr", "const size_t *", castKind="NoOp")
            return dict(at=pos, op="copy", name=self.pointer(dst,"fresh"),
                        src=self.pointer(owner,"owner"), size=self.word(size))
        if kind == "BinaryOperator" and ty(n) == PTR:
            lhs,rhs = node(n, "BinaryOperator", PTR, 2, opcode="=")
            name = self.owner(lhs)
            if rhs.get("castKind") == "NullToPointer":
                self.zero(rhs)
                return dict(at=pos, op="clear", name=name)
            return dict(at=pos, op="move", name=name, src=self.pointer(rhs,"fresh"))
        return super().statement(n)


def parse(ast, source, record, definitions, externs=None):
    roots = node(ast, "TranslationUnitDecl")
    main = [n for n in roots if not n.get("isImplicit") and "includedFrom" not in n.get("loc",{})]
    prefix = len(PRIMITIVES) if externs else 0
    require(len(main) == len(definitions)+(2 if record else 0)+prefix and roots[-len(main):] == main,
            0, "unexpected translation unit declarations")
    size, = [n for n in roots if n.get("name") == "size_t" and n.get("kind") == "TypedefDecl"]
    require(ty(size) == "unsigned long", 0, "expected LP64 size_t")
    for decl in main:
        for n in walk(decl):
            if ty(n) in (SZ,"const size_t"):
                require(n["type"].get("typeAliasDeclId") == size["id"], n, "wrong size_t declaration")
    reader = HeapReader(source, main[:prefix], externs) if externs else Reader(source)
    main = main[prefix:]
    layout = None
    if record:
        layout = reader.record(record, *main[:2])
        main = main[2:]
    funcs = [reader.function(n,*spec) for n,spec in zip(main,definitions)]
    return dict(schema=reader.schema, record=layout, functions=funcs)


def extract(raw: bytes) -> dict:
    profile = source_profile(raw)
    env = {k:v for k,v in os.environ.items() if k not in
           {"CPATH","C_INCLUDE_PATH","CPLUS_INCLUDE_PATH","CCC_OVERRIDE_OPTIONS",
            "GCC_EXEC_PREFIX","COMPILER_PATH"}}
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp,"unit.c").write_bytes(raw)
        cmd = [CLANG,*FLAGS,"-Xclang","-ast-dump=json","-fsyntax-only","unit.c"]
        try:
            p = subprocess.run(cmd,cwd=tmp,env=env,capture_output=True,timeout=15)
        except (OSError,subprocess.TimeoutExpired) as e:
            raise Rejected(0, f"Clang failed: {e}") from e
        if p.returncode:
            error = p.stderr.decode(errors="replace")
            match = re.search(r"unit.c:(\d+):(\d+):",error)
            pos = 0
            if match:
                pos = sum(map(len,raw.splitlines(True)[:int(match[1])-1]))+int(match[2])-1
            raise Rejected(pos,error[:1200].strip() or "Clang rejected unit")
        try:
            return parse(json.loads(p.stdout), *profile)
        except Rejected:
            raise
        except (IndexError, KeyError, ValueError, RecursionError, TypeError) as e:
            raise Rejected(0, f"unexpected Clang AST: {e}") from e
