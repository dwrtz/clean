"""Typed Clang 19 AST recognizer for the six-function vector profile.

The driver pins vec.h, the allocator contract and LP64 target. This module
checks the control and effect structure including all call and field identities.
Only parsed operands and explicitly modeled control choices cross into Lean.
"""
import re


class Rejected(ValueError):
    pass


def require(ok, why):
    if not ok:
        raise Rejected(why)


VP, PTR, U32, SZ, UL, BOOL = "Vec *", "uint32_t *", "uint32_t", "size_t", "unsigned long", "_Bool"
SIGNATURES = {
    "alloc32": (PTR, SZ),
    "release32": ("void", PTR),
    "vec_init": ("void", VP),
    "vec_destroy": ("void", VP),
    "vec_reserve": (BOOL, VP, SZ),
    "vec_resize": (BOOL, VP, SZ, U32),
    "vec_push": (BOOL, VP, U32),
    "vec_pop": (BOOL, VP, PTR),
}
PUBLIC = tuple(SIGNATURES)[2:]
COPY = "__builtin_memcpy"
EXPECT = "__builtin_expect"
BUILTINS = {
    COPY: "void *(void *, const void *, unsigned long)",
    EXPECT: "long (long, long)",
}
NOINLINE = "__attribute__((noinline))\n"
LOOP_ONLY = 2**64 - 1


def validate_source(raw):
    """Bind contract markers to exact definition extents before preprocessing."""
    require(len(raw) <= 16384 and raw.isascii(), "expected an ASCII vector unit of at most 16 KiB")
    src = raw.decode("ascii")
    top = re.match(r'\s*#include "vec.h"[ \t]*\r?\n', src)
    require(top, 'expected only #include "vec.h"')
    cursor = top.end()
    ranges = {}
    for name in PUBLIC:
        marker = "/*@ contract Vec." + name[4:] + "_v1; @*/"
        hdr = re.compile(r"\s*" + re.escape(marker) + r"\s*").match(src, cursor)
        require(hdr, f"missing or misplaced {marker}")
        begin = hdr.end()
        signature_start = begin
        if name == "vec_reserve" and src.startswith(NOINLINE, begin):
            signature_start += len(NOINLINE)
        typ = "bool" if SIGNATURES[name][0] == BOOL else "void"
        require(re.match(typ + r"\s+" + name + r"\s*\(", src[signature_start:]),
                f"contract must bind to {name}")
        opening = src.find("{", begin)
        require(opening >= 0 and ";" not in src[begin:opening], f"expected definition of {name}")
        depth = 1
        cursor = opening + 1
        while depth and cursor < len(src):
            depth += (src[cursor] == "{") - (src[cursor] == "}")
            cursor += 1
        require(depth == 0, f"unterminated function {name}")
        body = src[signature_start:cursor]
        allowed = {"vec_reserve": COPY, "vec_push": EXPECT}.get(name)
        permitted = (re.sub(r"\b" + allowed + r"\b(?=\s*\()", "", body, count=1)
                     if allowed else body)
        require(re.fullmatch(r"[a-zA-Z0-9_\s(){}?,;:=+<>*/!\[\]-]+", body)
                and all(token not in permitted for token in ("__", "??", "/*", "//", "_Pragma")),
                f"{name}: unexpected directive, comment or special token")
        ranges[name] = (begin, cursor - 1)
    require(not src[cursor:].strip(), "extra input after vec_pop")
    return ranges


def ty(n):
    # Clang 19 can print the same C17 Boolean type either way even
    # for the fixed prototypes. The trusted header includes <stdbool.h>.
    t = n.get("type", {}).get("qualType")
    return re.sub(r"\bbool\b", "_Bool", t) if t else t


def loc(n):
    point = n.get("range", {}).get("begin", {})
    return point.get("expansionLoc", point).get("offset", "?")


def node(n, kind, t=None, arity=None, **attrs):
    kids = n.get("inner", [])
    require(n.get("kind") == kind and (t is None or ty(n) == t)
            and (arity is None or len(kids) == arity)
            and all(n.get(k) == v for k, v in attrs.items()),
            f"byte {loc(n)}: expected {kind} {t or ''} {attrs} with {arity} children, "
            f"saw {n.get('kind')} {ty(n)} {n.get('opcode', '')} with {len(kids)}")
    return kids


def one(n, kind, t=None, **attrs):
    return node(n, kind, t, 1, **attrs)[0]


def op(n, sym, t="int"):
    return node(n, "BinaryOperator", t, 2, opcode=sym)


def cast(n, t, kind="LValueToRValue"):
    return one(n, "ImplicitCastExpr", t, castKind=kind)


def literal(n, t=SZ):
    if n["kind"] == "ImplicitCastExpr":
        n = cast(n, t, "IntegralCast")
    else:
        require(ty(n) == UL, f"byte {loc(n)}: expected size_t literal")
    node(n, "IntegerLiteral", arity=0)
    value = int(n["value"])
    require(ty(n) in ("int", "unsigned int", "long", UL) and 0 <= value < 2**64,
            "expected nonnegative literal that fits size_t")
    return value


def null(n, assignment=False):
    inner = cast(n, PTR, "NullToPointer" if assignment else "BitCast")
    cv = one(inner, "ParenExpr", "void *")
    z = one(cv, "CStyleCastExpr", "void *", castKind="NullToPointer")
    node(z, "IntegerLiteral", "int", 0, value="0")


def ret(n, expected=None):
    v = cast(one(n, "ReturnStmt"), BOOL, "IntegralToBoolean")
    node(v, "IntegerLiteral", "int", 0)
    require(v["value"] in ("0", "1"), f"byte {loc(n)}: expected Boolean result")
    actual = v["value"] == "1"
    require(expected is None or actual == expected, f"byte {loc(n)}: unexpected return value")
    return actual


def element_size(y):
    node(y, "UnaryExprOrTypeTraitExpr", UL, 0, name="sizeof")
    require(y["argType"]["qualType"] == U32 and y["argType"]["desugaredQualType"] == "unsigned int",
            "expected sizeof(uint32_t)")


def max_count(n):
    x, y = op(n, "/", UL)
    node(x, "IntegerLiteral", UL, 0, value=str(2**64-1))
    element_size(y)


def local(n, t):
    var = one(n, "DeclStmt")
    require(not var.get("storageClass") and not var.get("tls"), "expected automatic local")
    return var, one(var, "VarDecl", t, init="c")


def ref(n, decl):
    node(n, "DeclRefExpr", ty(decl), 0)
    require(n["referencedDecl"]["id"] == decl["id"],
            f"byte {loc(n)}: expected reference to {decl['name']}")


def read(n, decl):
    ref(cast(n, ty(decl)), decl)


def stride(n, idx):
    if n["kind"] == "UnaryOperator":
        ref(one(n, "UnaryOperator", SZ, opcode="++"), idx)
        return 1
    lhs, rhs = node(n, "CompoundAssignOperator", SZ, 2, opcode="+=")
    ref(lhs, idx)
    for key in ("computeLHSType", "computeResultType"):
        t = n[key]
        require(t.get("desugaredQualType", t["qualType"]) == UL, "incorrect step precision")
    return literal(rhs)


def signature(n, name, definition, noinline=False):
    result, *params = SIGNATURES[name]
    sig = result + ("" if result.endswith("*") else " ") + "(" + ", ".join(params) + ")"
    args = node(n, "FunctionDecl", sig, len(params)+int(definition)+int(noinline),
                name=name, mangledName=name)
    if noinline:
        require(definition and name == "vec_reserve", "noinline only permitted on vec_reserve")
        node(args[-1], "NoInlineAttr", arity=0)
        args = args[:-1]
    require(not n.get("storageClass") and not n.get("inline"), "unexpected function linkage")
    for arg, t in zip(args, params):
        node(arg, "ParmVarDecl", t, 0)
        require(not arg.get("storageClass"), "unexpected parameter storage class")
    return args


class Checker:
    def __init__(self, declarations, builtins):
        record, typedef, *prototypes = declarations
        fields = node(record, "RecordDecl", arity=3, tagUsed="struct", completeDefinition=True)
        self.fields = {}
        for field, (name, t) in zip(fields, (("data", PTR), ("len", SZ), ("cap", SZ))):
            node(field, "FieldDecl", t, 0, name=name)
            self.fields[name] = field
        tag = one(typedef, "TypedefDecl", "struct Vec", name="Vec")
        require(tag["ownedTagDecl"]["id"] == record["id"], "Vec typedef does not name its record")
        self.functions = {}
        for name, proto in zip(SIGNATURES, prototypes):
            signature(proto, name, False)
            self.functions[name] = proto
        self.builtins = builtins

    def function(self, name, decl, noinline):
        *params, compound = signature(decl, name, True, noinline)
        require(decl.get("previousDecl") == self.functions[name]["id"], f"wrong declaration of {name}")
        self.functions[name] = decl
        self.v = params[0]
        return params[1:], node(compound, "CompoundStmt")

    def call(self, n, name):
        t, *params = SIGNATURES[name]
        f, *args = node(n, "CallExpr", t, len(params)+1)
        ref(one(f, "ImplicitCastExpr", castKind="FunctionToPointerDecay"), self.functions[name])
        return args

    def builtin_ref(self, fn, name, pointer_type):
        ref = cast(fn, pointer_type, "BuiltinFnToFnPtr")
        node(ref, "DeclRefExpr", "<builtin fn type>", 0)
        require(name in self.builtins, f"missing builtin declaration for {name}")
        target = self.builtins.pop(name)
        node(ref["referencedDecl"], "FunctionDecl", BUILTINS[name], id=target["id"], name=name)

    def field(self, n, name, load=True):
        field = self.fields[name]
        if load:
            n = cast(n, ty(field))
        p = one(n, "MemberExpr", ty(field), isArrow=True, name=name, referencedMemberDecl=field["id"])
        read(p, self.v)

    def store(self, n, name):
        lhs, rhs = op(n, "=", ty(self.fields[name]))
        self.field(lhs, name, False)
        return rhs

    def releases(self, stmts):
        require(len(stmts) <= 2, "too many release statements")
        for s in stmts:
            guard, call = node(s, "IfStmt", arity=2)
            value, z = op(guard, "!=")
            self.field(value, "data")
            null(z)
            ptr, = self.call(call, "release32")
            self.field(ptr, "data")
        return len(stmts)

    def check_reserve_call(self, stmt, count):
        guard, error = node(stmt, "IfStmt", arity=2)
        call = one(guard, "UnaryOperator", "int", opcode="!")
        recv, amount = self.call(call, "vec_reserve")
        read(recv, self.v)
        read(amount, count)
        ret(error, False)

    def cell(self, n, idx=None, buffer=None):
        ptr, sub = node(n, "ArraySubscriptExpr", U32, 2)
        if buffer is None:
            self.field(ptr, "data")
        else:
            read(ptr, buffer)
        if idx is None:
            self.field(sub, "len")
        else:
            read(sub, idx)

    def loop(self, n, idx, *, new_buffer=None, count=None, fill=None):
        guard, body = node(n, "WhileStmt", arity=2)
        it, end = op(guard, "<")
        read(it, idx)
        store, update = node(body, "CompoundStmt", arity=2)
        dst, src = op(store, "=", U32)
        self.cell(dst, idx, new_buffer)
        if new_buffer is not None:
            name = one(end, "ImplicitCastExpr", SZ, castKind="LValueToRValue").get("name")
            require(name in ("len", "cap"), "unexpected copy bound")
            self.field(end, name)
            self.cell(cast(src, U32), idx)
        else:
            read(end, count)
            read(src, fill)
        step = stride(update, idx)
        return (step, name == "cap") if new_buffer is not None else step

    def init(self, params, body):
        require(len(body) == 3, "expected exactly three header initializers")
        null(self.store(body[0], "data"), True)
        return {"init_len":literal(self.store(body[1], "len")),
                "init_cap":literal(self.store(body[2], "cap"))}

    def destroy(self, params, body):
        require(1 <= len(body) <= 3, "expected release site then reset")
        frees = self.releases(body[:-1])
        arg, = self.call(body[-1], "vec_init")
        read(arg, self.v)
        return {"destroy_frees":frees}

    def bulk_copy(self, stmt, p):
        guard, call = node(stmt, "IfStmt", arity=2)
        length, zero = op(guard, "!=")
        self.field(length, "len")
        require(literal(zero) == 0, "bulk copy must skip exactly the empty prefix")
        fn, dst, src, size = node(call, "CallExpr", "void *", 4)
        self.builtin_ref(fn, COPY, "void *(*)(void *, const void *, unsigned long)")
        read(cast(dst, "void *", "BitCast"), p)
        self.field(cast(src, "const void *", "BitCast"), "data")
        length, width = op(size, "*", UL)
        self.field(length, "len")
        element_size(width)

    def copy_loop(self, index, loop, p):
        i, initial = local(index, SZ)
        require(literal(initial) == 0, "copy must start at zero")
        return self.loop(loop, i, new_buffer=p)

    def copy_threshold(self, guard):
        length, value = op(guard, ">=")
        # LL and ULL suffixes promote both operands to unsigned long long.
        # This preserves every size_t value on the pinned LP64 target.
        if ty(length) == "unsigned long long":
            length = cast(length, "unsigned long long", "IntegralCast")
            if value["kind"] == "ImplicitCastExpr":
                value = cast(value, "unsigned long long", "IntegralCast")
                node(value, "IntegerLiteral", "long long", 0)
            else:
                node(value, "IntegerLiteral", "unsigned long long", 0)
            cutoff = int(value["value"])
        else:
            cutoff = literal(value)
        self.field(length, "len")
        require(0 < cutoff < 2**32, "expected positive 32-bit copy threshold")
        return cutoff

    def reserve(self, params, body):
        count, = params
        require(8 <= len(body) <= 11, "unexpected reserve control flow")
        small, huge, *growth, set_data, set_cap, success = body
        early = growth[0].get("kind") == "IfStmt"
        if early:
            self.releases([growth.pop(0)])
        require(len(growth) >= 3, "expected allocation, outcome and copy")
        alloc, oom, *middle = growth
        guard, enough = node(small, "IfStmt", arity=2)
        c, cap = op(guard, "<=")
        read(c, count)
        self.field(cap, "cap")
        ret(enough, True)
        guard, fail = node(huge, "IfStmt", arity=2)
        size, bound = op(guard, ">")
        read(size, count)
        max_count(bound)
        ret(fail, False)
        p, allocation = local(alloc, PTR)
        amount, = self.call(allocation, "alloc32")
        read(amount, count)
        guard, error = node(oom, "IfStmt", arity=2)
        ptr, z = op(guard, "==")
        read(ptr, p)
        null(z)
        oom_success = ret(error)
        if COPY in self.builtins:
            copy, *release = middle
            if copy.get("hasElse"):
                guard, bulk, scalar = node(copy, "IfStmt", arity=3, hasElse=True)
                cutoff = self.copy_threshold(guard)
                self.bulk_copy(one(bulk, "CompoundStmt"), p)
                index, loop = node(scalar, "CompoundStmt", arity=2)
                step, tail = self.copy_loop(index, loop, p)
            else:
                self.bulk_copy(copy, p)
                cutoff, step, tail = 0, 1, False
        else:
            require(len(middle) >= 2, "expected complete typed copy loop")
            index, loop, *release = middle
            cutoff = LOOP_ONLY
            step, tail = self.copy_loop(index, loop, p)
        frees = self.releases(release)
        require(not (early and frees), "unexpected release both before and after copy")
        read(self.store(set_data, "data"), p)
        read(self.store(set_cap, "cap"), count)
        ret(success, True)
        return {"reserve_frees":frees, "copy_step":step, "oom_success":oom_success,
                "cutoff":cutoff, "early":early, "tail":tail}

    def resize(self, params, body):
        count, fill = params
        require(len(body) == 5, "unexpected resize control flow")
        call, index, loop, assign, done = body
        self.check_reserve_call(call, count)
        i, initial = local(index, SZ)
        self.field(initial, "len")
        step = self.loop(loop, i, count=count, fill=fill)
        read(self.store(assign, "len"), count)
        ret(done, True)
        return {"fill_step":step}

    def push(self, params, body):
        x, = params
        if len(body) == 1:
            ret(body[0], False)
            # No growth expressions exist on this path. These fields are unused.
            return {"initial":4, "factor":2, "refuse":True}
        require(len(body) == 4, "unexpected push control flow")
        grow, write, advance, done = body
        guard, branch = node(grow, "IfStmt", arity=2)
        if EXPECT in self.builtins:
            fn, condition, prediction = node(guard, "CallExpr", "long", 3)
            self.builtin_ref(fn, EXPECT, "long (*)(long, long)")
            node(cast(prediction, "long", "IntegralCast"), "IntegerLiteral", "int", 0, value="0")
            guard = cast(condition, "long", "IntegralCast")
        lhs, rhs = op(guard, "==")
        self.field(lhs, "len")
        self.field(rhs, "cap")
        check, next_size, call = node(branch, "CompoundStmt", arity=3)
        guard, fail = node(check, "IfStmt", arity=2)
        cap, lim = op(guard, ">")
        self.field(cap, "cap")
        base, divisor = op(lim, "/", UL)
        max_count(one(base, "ParenExpr", UL))
        require(literal(divisor, UL) == 2, "expected halved element bound")
        ret(fail, False)
        nxt, init = local(next_size, SZ)
        cond, seed, grow = node(init, "ConditionalOperator", SZ, 3)
        cap, z = op(cond, "==")
        self.field(cap, "cap")
        require(literal(z) == 0, "expected empty capacity test")
        cap, factor = op(grow, "*", SZ)
        self.field(cap, "cap")
        self.check_reserve_call(call, nxt)
        dst, value = op(write, "=", U32)
        self.cell(dst)
        read(value, x)
        self.field(one(advance, "UnaryOperator", SZ, opcode="++"), "len", False)
        ret(done, True)
        return {"initial":literal(seed), "factor":literal(factor), "refuse":False}

    def pop(self, params, body):
        out, = params
        require(len(body) == 4, "unexpected pop control flow")
        empty, dec, assign, done = body
        cond, result = node(empty, "IfStmt", arity=2)
        length, z = op(cond, "==")
        self.field(length, "len")
        require(literal(z) == 0, "pop must guard empty input")
        self.field(one(dec, "UnaryOperator", SZ, opcode="--"), "len", False)
        dst, src = op(assign, "=", U32)
        read(one(dst, "UnaryOperator", U32, opcode="*"), out)
        self.cell(cast(src, U32))
        ret(done, True)
        return {"pop_empty":ret(result)}


def extract(raw, ast):
    ranges = validate_source(raw)
    try:
        roots = node(ast, "TranslationUnitDecl")
        # Clang inserts implicit declarations on first use. Consume each
        # allowed declaration at exactly one checked call site.
        builtins = {}
        for builtin in roots:
            if not builtin.get("isImplicit") or builtin.get("kind") != "FunctionDecl":
                continue
            name = builtin["name"]
            require(name in BUILTINS and name not in builtins, "unexpected implicit function")
            attrs = node(builtin, "FunctionDecl", BUILTINS[name], name=name, mangledName=name,
                         isImplicit=True, storageClass="extern")
            require(any(n["kind"] == "BuiltinAttr" and n.get("implicit") for n in attrs),
                    f"missing builtin attribute for {name}")
            builtins[name] = builtin
        roots = [n for n in roots if not (n.get("isImplicit") and n.get("kind") == "FunctionDecl")]
        main = [n for n in roots if not n.get("isImplicit") and "includedFrom" not in n.get("loc", {})]
        require(len(main) == len(PUBLIC) and roots[-len(PUBLIC):] == main,
                "expected only six function definitions after the trusted header")
        # The frozen header contributes the anonymous record, its typedef and eight prototypes.
        count = len(SIGNATURES)+2
        decls = roots[-len(PUBLIC)-count:-len(PUBLIC)]
        require(len(decls) == count and all("includedFrom" in n["loc"] for n in decls),
                "unexpected vector header declarations")
        checker = Checker(decls, builtins)
        values = {}
        for name, decl in zip(PUBLIC, main):
            start, end = ranges[name]
            require(loc(decl) == start and decl["range"]["end"]["offset"] == end,
                    f"{name} must span its annotated body")
            params, body = checker.function(name, decl, raw.startswith(NOINLINE.encode(), start))
            values.update(getattr(checker, name[4:])(params, body))
        require(not checker.builtins, "unused builtin declaration")
        return values
    except (IndexError, KeyError, TypeError, AttributeError) as error:
        raise Rejected(f"unexpected Clang AST in vector unit: {error}") from error
