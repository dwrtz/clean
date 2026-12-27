"""Common AST and expression helpers, carried over from M0."""
BYTE, INT = "unsigned char", "int"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
OPS = {"-":"sub", "+":"add", "<":"lt", ">=":"ge", ">":"gt", "<=":"le"}


class Rejected(Exception):
    def __init__(self, stage, message):
        super().__init__(message)
        self.stage = stage


def require(ok, msg, stage="unsupported"):
    if not ok:
        raise Rejected(stage, msg)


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
