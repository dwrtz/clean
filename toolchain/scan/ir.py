"""Untrusted C frontend, DAG builder and C/Lean printers for bounded byte scans.

Terms are immutable tuples. A node in C replaces operands with register numbers.
The two Lean-side renderings must match the two actual C files byte-for-byte.
"""
import re
from dataclasses import dataclass

SYMS = dict(add="+", sub="-", mul="*", band="&", bor="|", xor="^", eq="==",
            ne="!=", lt="<", le="<=", gt=">", ge=">=")
NEON = dict(add="add", sub="sub", mul="mul", band="and", bor="orr", xor="eor",
            lo="min", hi="max", eq="ceq", ne="ceq", lt="clt", le="cle", gt="cgt", ge="cge")
REDUCE = dict(sum="vaddlvq_u8", minimum="vminvq_u8", maximum="vmaxvq_u8")
ZERO = ("lit", 0)
X = ("load", 0)


def check(cond, message):
    if not cond:
        raise ValueError(message)


def children(node):
    return node[2:] if node[0] == "delay" else () if node[0] in ("lit", "load") else node[1:]


def map_args(node, fn):
    return node[:len(node)-len(children(node))] + tuple(fn(x) for x in children(node))


def postorder(tree):
    for x in children(tree):
        yield from postorder(x)
    yield tree


def replace(tree, a, b):
    return b if tree == a else map_args(tree, lambda t: replace(t, a, b))


@dataclass
class Pass:
    vector: bool
    code: list
    sinks: list
    guard: int = None

    def outputs(self):
        wires = []
        for i, node in enumerate(self.code):
            check(all(0 <= r < i for r in children(node)), "undefined register")
            wires.append(map_args(node, wires.__getitem__))
        return [(m, wires[r] if self.guard is None else ("pick", wires[self.guard], wires[r], ZERO))
                for m, r in self.sinks]


def lower(outputs, vector=True, predicate=None, reverse=False):
    """Hash-cons surviving terms across all sinks of this pass."""
    code, indexes = [], {}

    def address(t):
        if t not in indexes:
            if reverse:
                for child in reversed(children(t)):
                    address(child)
            node = map_args(t, address)
            indexes[t] = len(code)
            code.append(node)
        return indexes[t]

    guard = None
    if predicate is not None:
        check(all(t[0] == "pick" and t[1] == predicate and t[3] == ZERO and m != "minimum"
                  for m,t in outputs), "guard is not shared")
        outputs = [(m,t[2]) for m,t in outputs]
        # All state updates must precede any possible skip.
        for _, t in outputs:
            for x in postorder(t):
                if x[0] == "delay":
                    address(x)
        guard = address(predicate)
        # A preexisting predicate below a required delay cannot guard this suffix.
        check(all(k[0] != "delay" for k in code[guard+1:]), "unsafe early exit")
    sinks = [(m, address(t)) for m,t in outputs]
    return Pass(vector, code, sinks, guard)


def rhs(node, idx, vector):
    op = node[0]
    if op == "load":
        off = f" + {node[1]}" if node[1] else ""
        return f"vld1q_u8(p + i{off})" if vector else f"p[i{off}]"
    if op == "lit":
        return f"vdupq_n_u8({node[1]})" if vector else str(node[1])
    if op == "delay":
        return f"vextq_u8(d{idx}, v{node[2]}, 15)" if vector else f"h{idx}"
    if op == "pick":
        c,a,b = node[1:]
        return (f"vbslq_u8(vceqzq_u8(v{c}), v{b}, v{a})" if vector
                else f"v{c} ? v{a} : v{b}")
    a,b = node[1:]
    if not vector:
        if op in ("lo", "hi"):
            return f"v{a} {'<' if op == 'lo' else '>'} v{b} ? v{a} : v{b}"
        return f"v{a} {SYMS[op]} v{b}"
    call = f"v{NEON[op]}q_u8(v{a}, v{b})"
    if op == "ne":
        call = f"vmvnq_u8({call})"
    if op in ("eq", "ne", "lt", "le", "gt", "ge"):
        return f"vshrq_n_u8({call}, 7)"
    return call


def render(reach, program):
    lines = ["#include <stddef.h>", "#include <stdint.h>"]
    if any(b.vector for b in program):
        lines.append("#include <arm_neon.h>")
    end = f"n > {reach} ? n - {reach} : 0" if reach else "n"
    lines += ["", "static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {",
              f"    const size_t end = {end};"]
    offset = 0
    for stage in program:
        lines += ["    {", "        size_t i = 0;"]
        for j,(kind,_) in enumerate(stage.sinks):
            lines.append(f"        uint64_t r{j} = {255 if kind == 'minimum' else 0};")
        for vector in ([True, False] if stage.vector else [False]):
            ty = "uint8x16_t" if vector else "uint8_t"
            carry = "d" if vector else "h"
            for j,node in enumerate(stage.code):
                if node[0] == "delay":
                    value = (f"vdupq_n_u8({node[1]})" if vector else
                             f"vgetq_lane_u8(d{j}, 15)" if stage.vector else node[1])
                    lines.append(f"        {ty} {carry}{j} = {value};")
            lines.append("        for (; end - i >= 16; i += 16) {" if vector else
                         "        for (; i < end; ++i) {")
            indent = "            "
            for j,node in enumerate(stage.code):
                lines.append(f"{indent}{ty} v{j} = {rhs(node, j, vector)};")
                if node[0] == "delay":
                    lines.append(f"{indent}{carry}{j} = v{node[2]};")
                if j == stage.guard:
                    test = f"vmaxvq_u8(v{j})" if vector else f"v{j}"
                    lines.append(indent + "if (" + test + ") {")
                    indent += "    "
            for j,(kind,reg) in enumerate(stage.sinks):
                arg = f"v{reg}"
                if vector:
                    if stage.guard is not None:
                        arg = f"vbslq_u8(vceqzq_u8(v{stage.guard}), vdupq_n_u8(0), {arg})"
                    arg = f"{REDUCE[kind]}({arg})"
                if kind == "sum":
                    lines.append(f"{indent}r{j} += {arg};")
                else:
                    cmp = "<" if kind == "minimum" else ">"
                    lines.append(f"{indent}if ({arg} {cmp} r{j}) r{j} = {arg};")
            if stage.guard is not None:
                lines.append("            }")
            lines.append("        }")
        for j in range(len(stage.sinks)):
            lines.append(f"        out[{offset+j}] = r{j};")
        lines.append("    }")
        offset += len(stage.sinks)
    return "\n".join([*lines, "}", ""])


def parse_scalar(text):
    """Read an ordinary straight-line scalar loop, including explicit carry updates."""
    m = re.search(r"const size_t end = n(?: > ([0-9]+))?", text)
    check(m, "missing length")
    reach = int(m[1] or 0)
    passes = []
    for block in text.split("\n    {\n")[1:]:
        code, sinks = [], []
        seeds = dict(re.findall(r"uint8_t h(\d+) = (\d+);", block))
        for line in block.splitlines():
            line = line.strip()
            if line.startswith("uint8_t v"):
                j = len(code)
                check(line.startswith(f"uint8_t v{j} = "), "unordered SSA")
                expr = line.split(" = ")[1].rstrip(";")
                if z := re.fullmatch(r"p\[i(?: \+ (\d+))?\]", expr):
                    node = ("load", int(z[1] or 0))
                elif expr.isdecimal():
                    node = ("lit", int(expr))
                elif expr == f"h{j}":
                    z = re.search(fr"h{j} = v(\d+);", block)
                    check(z and str(j) in seeds, "missing state update")
                    node = ("delay", int(seeds[str(j)]), int(z[1]))
                elif z := re.fullmatch(r"v(\d+) \? v(\d+) : v(\d+)", expr):
                    node = ("pick", *map(int,z.groups()))
                elif z := re.fullmatch(r"v(\d+) (\S+) v(\d+)( \? v\d+ : v\d+)?", expr):
                    op = ({"<":"lo", ">":"hi"} if z[4] else {v:k for k,v in SYMS.items()}).get(z[2])
                    check(op, "unsupported operator")
                    node = (op, int(z[1]), int(z[3]))
                else:
                    raise ValueError(f"unsupported C expression {expr!r}")
                check(node[0] != "load" or node[1] <= reach, "read outside window")
                check(node[0] not in ("lit","delay") or node[1] < 256, "byte out of range")
                code.append(node)
            if z := re.fullmatch(r"r\d+ \+= v(\d+);", line):
                sinks.append(("sum",int(z[1])))
            if z := re.fullmatch(r"if \(v(\d+) ([<>]) r\d+\) r\d+ = v\d+;", line):
                sinks.append(("minimum" if z[2] == "<" else "maximum",int(z[1])))
        stage = Pass(False, code, sinks)
        check(code and sinks and all(i < len(code) for _,i in sinks), "empty or unbound sink")
        stage.outputs()
        passes.append(stage)
    check(passes and reach < 2**56 and render(reach, passes) == text,
          "unsupported syntax or noncanonical C, failed round trip")
    return reach, passes
