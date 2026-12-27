"""Typed Clang 19 recognizer for two read-only SAD loop profiles.

The declarative control skeleton is checked, not guessed. Each loop parameter,
the byte expression, and the lane order are extracted from the submitted AST.
Unsupported nodes and extra statements fail closed before proof generation.
"""
import re

from clv import BYTE, INT, children, ctype, lower, require

MARKER = "/*@ contract Sad.exact_v1; @*/"
U8P, U32, U64, VEC, LANES = "const uint8_t *", "uint32_t", "uint64_t", "__m256i", "uint64_t[4]"
MEMCPY = "__builtin_memcpy"
HALF = "__m128i"


def validate_source(raw, variant):
    """Restrict inputs before preprocessing, including the unfiltered part of the TU."""
    require(variant in ("scalar", "avx2"), "unknown kernel profile")
    require(len(raw) <= 8192 and raw.isascii(), "expected ASCII kernel of at most 8 KiB")
    src = raw.decode("ascii").lstrip()
    headers = ["stdint.h"] + (["immintrin.h"] if variant == "avx2" else [])
    for header in headers:
        directive = f"#include <{header}>"
        line, sep, rest = src.partition("\n")
        require(sep and line.rstrip() == directive, f"expected {directive} only")
        src = rest.lstrip()
    require(src.startswith(MARKER), "missing or changed public contract", "contract")
    body = src[len(MARKER):].lstrip()
    require(re.fullmatch(r"[a-zA-Z0-9_\s(){}?,;:=+<>*&\[\]-]+", body)
            and "_Pragma" not in body and "??" not in body
            and "__" not in body.replace(MEMCPY, "").replace(VEC, "").replace(HALF, ""),
            "extra comments, directives or special spellings are excluded")
    require(re.match(rf"uint64_t\s+sad_{variant}\s*\(", body), "unexpected public signature")
    proto, _, block = body.partition("{")
    require(";" not in proto and "}" not in proto and block, "expected a single definition")
    depth = 1
    for ch in block.rstrip():
        require(depth > 0, "trailing input after kernel")
        depth += (ch == "{") - (ch == "}")
    require(depth == 0, "unbalanced kernel braces")
    return len(raw) - len(body)


def check(node, kind, ty=None, **fields):
    where = node.get("range", {}).get("begin", {}).get("offset", "?")
    require(node.get("kind") == kind and (ty is None or ctype(node) == ty)
            and all(node.get(k) == v for k, v in fields.items()),
            f"byte {where}: expected {kind} {ty or ''} {fields}, saw {node.get('kind')} {ctype(node)}")
    return node


def one(node, kind, ty=None, **fields):
    return children(check(node, kind, ty, **fields), 1)[0]


def binary(node, op, ty):
    return children(check(node, "BinaryOperator", ty, opcode=op), 2)


def cast(node, kind, ty):
    return one(node, "ImplicitCastExpr", ty, castKind=kind)


def immediate(node, limit):
    """Support int literals, unsigned int literals and their lossless widening."""
    if node["kind"] == "ImplicitCastExpr":
        require(ctype(node) in (U32, U64, "unsigned int"), "unexpected literal cast")
        node = one(node, "ImplicitCastExpr", castKind="IntegralCast")
    children(check(node, "IntegerLiteral"), 0)
    value = int(node["value"])
    require(ctype(node) in (INT, "unsigned int") and 0 <= value <= limit,
            "expected a nonnegative integer literal")
    return value


def var(node, ty, init):
    check(node, "VarDecl", ty)
    require(not node.get("storageClass") and node.get("init") == ("c" if init else None),
            "expected ordinary automatic local")
    children(node, int(init))
    return node


def initialized(stmt, ty):
    decl = var(one(stmt, "DeclStmt"), ty, True)
    return decl, decl["inner"][0]


def ref(node, decl):
    children(check(node, "DeclRefExpr", ctype(decl)), 0)
    require(node["referencedDecl"]["id"] == decl["id"], f"expected reference to {decl['name']}")


def read(node, decl):
    ref(cast(node, "LValueToRValue", ctype(decl)), decl)


def accumulate(node, decl):
    t = ctype(decl)
    lhs, rhs = children(check(node, "CompoundAssignOperator", t, opcode="+="), 2)
    for k in ("computeLHSType", "computeResultType"):
        data = node[k]
        require(data.get("desugaredQualType", data["qualType"]) ==
                {U32: "unsigned int", U64: "unsigned long"}[t], "unexpected update precision")
    ref(lhs, decl)
    return rhs


def step(node, idx):
    if node["kind"] == "UnaryOperator":
        ref(one(node, "UnaryOperator", U32, opcode="++"), idx)
        return 1
    return immediate(accumulate(node, idx), 2**32 - 1)


def byte_body(initial, result, diff, a, b, idx):
    """Replace precisely the two span-load forms by M0 byte variables."""
    def bind(n, depth=0):
        require(depth <= 32, "expression too deep")
        if n["kind"] == "ImplicitCastExpr" and ctype(n) == "uint8_t":
            access = cast(n, "LValueToRValue", "uint8_t")
            base, sub = children(check(access, "ArraySubscriptExpr", "const uint8_t"), 2)
            read(sub, idx)
            origin = cast(base, "LValueToRValue", U8P)
            decl = a if origin.get("referencedDecl", {}).get("id") == a["id"] else b
            ref(origin, decl)
            return {"kind":"DeclRefExpr", "type":{"qualType":BYTE}, "referencedDecl":{"id":decl["id"]}}
        return {**n, "inner":[bind(x, depth+1) for x in n.get("inner", [])]}

    require(ctype(initial) == ctype(result) == INT, "expected signed int byte computation")
    bindings = {a["id"]:(BYTE, ".a"), b["id"]:(BYTE, ".b")}
    init = lower(bind(initial), bindings)
    bindings[diff["id"]] = (INT, ".localD")
    ret = lower(bind(result), bindings)
    return f"⟨{init}, {ret}⟩"


def scalar_loop(loop, a, b, n, idx, total):
    guard, body = children(check(loop, "WhileStmt"), 2)
    op = guard.get("opcode")
    require(op in ("<", "<="), "unsupported scalar guard")
    lhs, rhs = binary(guard, op, INT)
    read(lhs, idx)
    read(rhs, n)
    start, update, advance = children(check(body, "CompoundStmt"), 3)
    diff, initial = initialized(start, INT)
    result = one(accumulate(update, total), "CStyleCastExpr", U64, castKind="IntegralCast")
    return {"byte": byte_body(initial, result, diff, a, b, idx),
            "inclusive": op == "<=", "scalar_step": step(advance, idx)}


def call(node, symbol, argc, vector=VEC):
    # Headers and target are fixed. No candidate-supplied prototypes or aliases.
    copy = symbol == MEMCPY
    fn, *args = children(check(node, "CallExpr", "void *" if copy else vector), 1 + argc)
    callee = one(fn, "ImplicitCastExpr",
                 castKind="BuiltinFnToFnPtr" if copy else "FunctionToPointerDecay")
    children(check(callee, "DeclRefExpr"), 0)
    sig = "void *(void *, const void *, unsigned long)" if copy else (
        f"{vector} (void)" if argc == 0 else f"{vector} ({vector}, {vector})")
    check(callee["referencedDecl"], "FunctionDecl", sig, name=symbol)
    return args


def copy_args(node, target, *, low_eight=False):
    dst, src, size = call(node, MEMCPY, 3)
    if low_eight:
        width = cast(size, "IntegralCast", "unsigned long")
        require(immediate(width, 8) == 8, "expected exactly eight input bytes")
    else:
        ref(one(size, "UnaryExprOrTypeTraitExpr", "unsigned long", name="sizeof"), target)
    return cast(dst, "BitCast", "void *"), cast(src, "BitCast", "const void *")


def load_vector(node, target, data, idx):
    dst, src = copy_args(node, target, low_eight=ctype(target) == HALF)
    ref(one(dst, "UnaryOperator", ctype(target) + " *", opcode="&"), target)
    base, offset = binary(src, "+", U8P)
    read(base, data)
    read(offset, idx)


def reduce_vector(copy, init, acc, lanes):
    dst, src = copy_args(copy, lanes)
    ref(cast(dst, "ArrayToPointerDecay", "uint64_t *"), lanes)
    ref(one(src, "UnaryOperator", "__m256i *", opcode="&"), acc)
    total, expr = initialized(init, U64)
    order = []
    for pos in range(3, -1, -1):
        if pos:
            expr, term = binary(expr, "+", U64)
        else:
            term = expr
        access = cast(term, "LValueToRValue", U64)
        base, lane = children(check(access, "ArraySubscriptExpr", U64), 2)
        ref(cast(base, "ArrayToPointerDecay", "uint64_t *"), lanes)
        order.append(immediate(lane, 3))
    return total, order[::-1]


def vector_guard(loop, n, idx):
    guard, body = children(check(loop, "WhileStmt"), 2)
    remaining, width = binary(guard, ">=", INT)
    length, index = binary(remaining, "-", U32)
    read(length, n)
    read(index, idx)
    return immediate(width, 2**32 - 1), check(body, "CompoundStmt")


def vector_prefix(stmts, a, b, n, idx):
    init, _, loop, array, copy, fold = stmts
    acc, zero = initialized(init, VEC)
    call(zero, "_mm256_setzero_si256", 0)
    limit, body = vector_guard(loop, n, idx)
    decl, load_x, load_y, assign, advance = children(check(body, "CompoundStmt"), 5)
    x, y = children(check(decl, "DeclStmt"), 2)
    load_vector(load_x, var(x, VEC, False), a, idx)
    load_vector(load_y, var(y, VEC, False), b, idx)
    lhs, add = binary(assign, "=", VEC)
    ref(lhs, acc)
    left, sad = call(add, "_mm256_add_epi64", 2)
    read(left, acc)
    xx, yy = call(sad, "_mm256_sad_epu8", 2)
    read(xx, x)
    read(yy, y)
    lanes = var(one(array, "DeclStmt"), LANES, False)
    total, order = reduce_vector(copy, fold, acc, lanes)
    return total, {"limit": limit, "step": step(advance, idx), "order": order}


def vector_suffix(loop, a, b, n, idx, total):
    """Two zeroed XMM vectors, eight bytes from each span, low SAD lane only."""
    limit, body = vector_guard(loop, n, idx)
    du, dv, load_u, load_v, ds, dl, copy, update, advance = children(body, 9)
    u, zero_u = initialized(du, HALF)
    v, zero_v = initialized(dv, HALF)
    call(zero_u, "_mm_setzero_si128", 0, HALF)
    call(zero_v, "_mm_setzero_si128", 0, HALF)
    load_vector(load_u, u, a, idx)
    load_vector(load_v, v, b, idx)
    sums, sad = initialized(ds, HALF)
    lhs, rhs = call(sad, "_mm_sad_epu8", 2, HALF)
    read(lhs, u)
    read(rhs, v)
    low = var(one(dl, "DeclStmt"), U64, False)
    dst, src = copy_args(copy, low)
    ref(one(dst, "UnaryOperator", U64 + " *", opcode="&"), low)
    ref(one(src, "UnaryOperator", HALF + " *", opcode="&"), sums)
    read(accumulate(update, total), low)
    return {"limit": limit, "step": step(advance, idx)}


def extract(raw, ast, variant):
    begin = validate_source(raw, variant)
    name = "sad_" + variant
    check(ast, "FunctionDecl", "uint64_t (const uint8_t *, const uint8_t *, uint32_t)",
          name=name, mangledName=name)
    require(ast["range"]["begin"]["offset"] == begin and
            ast["range"]["end"]["offset"] + 1 == len(raw.rstrip()),
            "AST must consume the entire approved translation unit")
    require(not ast.get("storageClass") and not ast.get("inline"), "unexpected linkage")
    def check_locations(node):
        for location in node.get("range", {}).values():
            require("expansionLoc" not in location, "macros inside kernel are unsupported")
        for child in node.get("inner", []):
            check_locations(child)
    check_locations(ast)
    a, b, n, body = children(ast, 4)
    for p, ty in zip((a, b, n), (U8P, U8P, U32)):
        children(check(p, "ParmVarDecl", ty), 0)
    stmts = check(body, "CompoundStmt").get("inner", [])
    require(len(stmts) in ((4,) if variant == "scalar" else (8, 9)), "unexpected kernel statements")
    suffix = None
    idx, initial = initialized(stmts[1], U32)
    if variant == "scalar":
        total, value = initialized(stmts[0], U64)
        require(immediate(value, 2**32 - 1) == 0, "nonzero initial sum")
        vector = None
    else:
        total, vector = vector_prefix(stmts[:6], a, b, n, idx)
        if len(stmts) == 9:
            suffix = vector_suffix(stmts[6], a, b, n, idx, total)
    read(one(stmts[-1], "ReturnStmt"), total)
    return {"start": immediate(initial, 2**32 - 1), "vector": vector, "suffix": suffix,
            **scalar_loop(stmts[-2], a, b, n, idx, total)}
