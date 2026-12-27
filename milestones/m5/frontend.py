"""Closed Ring.v1 recognizer for Clang 19's C17 JSON AST.

The driver pins the generator, its baseline, the header and the compiler.
Candidate discovery does not certify anything. Acceptance requires a match
against the complete typed translation unit of an independently compiled
reference, including all implicit conversions and declaration bindings.
"""
import re

if __package__:
    from .generator import generate
else:
    from generator import generate


class Rejected(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Rejected(reason)


FUNCTIONS = ("init", "destroy", "reserve", "write", "read", "append")
PUBLIC = tuple("ring_" + name for name in FUNCTIONS)
LOCAL = ("ParmVarDecl", "VarDecl")
ID_FIELDS = ("id", "previousDecl", "referencedMemberDecl", "typeAliasDeclId")


def validate_source(raw):
    """Check before invoking Clang. No source directives beyond ring.h."""
    require(len(raw) <= 32768 and raw.isascii(), "expected an ASCII Ring unit of at most 32 KiB")
    source = raw.decode("ascii")
    top = re.match(r'\s*#include "ring.h"[ \t]*\r?\n', source)
    require(top, 'expected only #include "ring.h"')
    cursor = top.end()
    spans = {}
    for suffix in FUNCTIONS:
        name = "ring_" + suffix
        marker = "/*@ contract Ring." + suffix + "_v1; @*/"
        header = re.compile(r"\s*" + re.escape(marker) + r"\s*").match(source, cursor)
        require(header, f"missing or misplaced {marker}")
        start = header.end()
        result = "void" if suffix in ("init", "destroy") else "bool"
        # No parameter array bounds. C can evaluate those on entry even
        # though Clang reports an adjusted pointer parameter in JSON.
        signature = re.compile(result + r"\s+" + name + r"\s*\([a-zA-Z0-9_*,\s]+\)\s*\{")
        match = signature.match(source, start)
        require(match, f"expected plain definition of {name} immediately after its marker")
        cursor = match.end()
        depth = 1
        while depth and cursor < len(source):
            depth += (source[cursor] == "{") - (source[cursor] == "}")
            cursor += 1
        require(depth == 0, f"unterminated {name}")
        body = source[start:cursor]
        plain = re.sub(r"\b__builtin_memcpy\b(?=\s*\()", "", body)
        require(re.fullmatch(r"[a-zA-Z0-9_\s(){}?,;:=+<>*!\[\]&|%-]+", body)
                and all(token not in plain for token in ("__", "_Pragma", "%:", "??")),
                f"{name}: unexpected directive, comment or special token")
        spans[name] = (start, cursor - 1)
    require(not source[cursor:].strip(), "extra input after ring_append")
    return spans


def walk(node):
    yield node
    for child in node.get("inner", []):
        yield from walk(child)


def candidate(ast):
    """Infer a single reference variant from Clang operands, never comments."""
    wraps = set()
    thresholds = []
    releases = 0
    for node in walk(ast):
        if node.get("kind") == "BinaryOperator":
            op = node["opcode"]
            if op in ("%", "&"):
                wraps.add(op)
            if op == ">=":
                value = node["inner"][1]
                if value["kind"] == "ImplicitCastExpr":
                    value = value["inner"][0]
                require(value["kind"] == "IntegerLiteral", "expected integer copy cutoff")
                thresholds.append(int(value["value"]))
        if (node.get("kind") == "DeclRefExpr"
                and node["referencedDecl"]["kind"] == "FunctionDecl"
                and node["referencedDecl"].get("name") == "release32"):
            releases += 1
    require(len(wraps) == 1, "expected one consistent ring index operation")
    require(not thresholds or (len(thresholds) == 3 and len(set(thresholds)) == 1
                               and 1 <= thresholds[0] <= 65536),
            "expected three equal copy cutoffs in 1..65536")
    require(releases in (1, 2), "unexpected release count")
    return dict(mask="&" in wraps, split=bool(thresholds),
                cutoff=thresholds[0] if thresholds else 0, release=releases == 2)


def canonical(ast):
    """Number Clang's process-specific pointer IDs by first occurrence.

    The same map covers declarations, uses, fields, prior prototypes, and
    typedefs. Distinct bindings remain distinct even under local renaming.
    """
    ids = {}

    def normalize(item):
        if isinstance(item, list):
            return [normalize(x) for x in item]
        if not isinstance(item, dict):
            return item
        out = {}
        for key in sorted(item):
            if key in ("loc", "range"):
                continue
            value = item[key]
            if key in ID_FIELDS:
                out[key] = ids.setdefault(value, len(ids))
            elif key == "name" and item.get("kind") in LOCAL:
                out[key] = "$local"
            elif key in ("qualType", "desugaredQualType"):
                out[key] = re.sub(r"\bbool\b", "_Bool", value)
            else:
                out[key] = normalize(value)
        return out

    return normalize(ast)


def tokens(raw, ast, spans):
    """Bind each contract to its definition and check the lexical profile.

    This secondary check covers source constructs erased before AST dumping.
    Ignore whitespace and only identifiers Clang resolved as local bindings.
    """
    locals_at = {}
    bound = []
    for decl in ast["inner"]:
        name = decl.get("name")
        if (decl.get("kind") != "FunctionDecl" or decl.get("isImplicit")
                or "includedFrom" in decl.get("loc", {})):
            continue
        begin = decl["range"]["begin"]
        extent = (begin.get("expansionLoc", begin)["offset"], decl["range"]["end"]["offset"])
        require(extent == spans.get(name), f"misbound contract for {name}")
        bound.append(name)
        for node in walk(decl):
            if node.get("kind") in LOCAL:
                pos, identifier = node["loc"], node["name"]
            elif (node.get("kind") == "DeclRefExpr"
                  and node["referencedDecl"]["kind"] in LOCAL):
                pos, identifier = node["range"]["begin"], node["referencedDecl"]["name"]
            else:
                continue
            locals_at[pos["offset"]] = identifier
    require(bound == list(spans), "expected six annotated function definitions")
    result = []
    for token in re.finditer(r"\w+|\S", raw.decode("ascii")):
        if token.start() in locals_at:
            require(token.group() == locals_at.pop(token.start()), "inconsistent local binding")
            result.append("$local")
        else:
            result.append(token.group())
    require(not locals_at, "unexpected local source location")
    return result


def extract(raw, ast, reference):
    spans = validate_source(raw)
    try:
        params = candidate(ast)
        expected = generate(**params)
        target = reference(expected)
        require(canonical(ast) == canonical(target), "typed AST differs from Ring.v1 reference")
        require(tokens(raw, ast, spans) == tokens(expected, target, validate_source(expected)),
                "source contains tokens outside Ring.v1")
        return params
    except (KeyError, IndexError, AttributeError, TypeError, RecursionError) as error:
        raise Rejected(f"unexpected Clang AST in Ring unit: {error}") from error
