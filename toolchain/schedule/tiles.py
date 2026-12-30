"""Untrusted schedule search and native emitter for CLean byte scans."""
from dataclasses import dataclass
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scan"))
import agent
import ir
import prove
from ir import check


@dataclass(frozen=True)
class Plan:
    order: tuple
    interleave: bool = False
    pipeline: bool = False

    def validate(self, block):
        check(block.vector and block.guard is None, "need an unguarded vector pass")
        check(1 <= len(self.order) <= 8, "tile width must be 1 to 8 vectors")
        straight = list(range(len(self.order)))
        check(sorted(self.order) == straight, "slots must form a permutation")
        check(list(self.order)==straight or all(x[0]!="delay" for x in block.code),
              "a delay requires increasing block order")

    def lean(self):
        return f"⟨{list(self.order)}, {str(self.interleave).lower()}, {str(self.pipeline).lower()}⟩"


BASE = Plan((0,))


def interchange(rows, cols):
    """Interchange the row/column loops inside one statically unrolled tile."""
    return tuple(i*cols+j for j in range(cols) for i in range(rows))


def custom(text):
    order, *options = text.split("+")
    check(all(s.isascii() and s.isdecimal() for s in order.split(",")),
          "expected comma-separated nonnegative slots")
    check(len(set(options)) == len(options) and set(options) <= {"interleave","pipeline"},
          "only +interleave and +pipeline are supported")
    return Plan(tuple(map(int, order.split(","))), "interleave" in options, "pipeline" in options)


def candidates(block, plans=()):
    # Bound the search, not the graph. Evaluate simple changes separately
    # before combining them. A delay forbids an out-of-order retirement.
    state = any(x[0]=="delay" for x in block.code)
    pool = {"incumbent":BASE, "unroll2":Plan((0,1)), "zip2":Plan((0,1),True),
            "pipe":Plan((0,),False,True)}
    if plans:
        pool = {"incumbent":BASE}
        for i, text in enumerate(plans):
            plan = custom(text)
            check(plan not in pool.values(), "duplicate schedule")
            pool[f"plan{i}"] = plan
    elif state:
        pool["zip4"] = Plan(tuple(range(4)),True)
        pool["zipPipe"] = Plan((0,1),True,True)
    else:
        pool["transpose"] = Plan(interchange(2,2))
        pool["transposePipe"] = Plan(interchange(2,2),True,True)
    for q in pool.values():
        q.validate(block)
    return pool


def capture(project):
    inputs = agent.capture(project)
    for filename in ("Tiles.lean","Kernel.lean"):
        data = (HERE/filename).read_bytes()
        check(data.startswith(b"import "), "unexpected Lean imports")
        inputs["Library.lean"] += data.split(b"\n",1)[1]
    return inputs


def parse(inputs):
    reach, a = ir.parse_scalar(inputs["scalar.h"].decode())
    b = ir.lower([output for stage in a for output in stage.outputs()])
    return reach, a, b


def key(s, j):
    return 8*j+s


def render(reach, b, plan):
    """Render a candidate for validation. Lean has its own complete grammar."""
    text = ir.render(reach,[b])
    if plan.order == (0,) and not plan.pipeline:
        return text
    step = 16*len(plan.order)
    out = []

    def emit(line, indent=12):
        out.append(" "*indent+line)

    def buffer(phase):
        for s in plan.order:
            for j,node in enumerate(b.code):
                if node[0] != "load":
                    continue
                name = "v"+str(key(s,j))
                if phase == "rotate":
                    emit(f"cur{name} = next{name};",16)
                else:
                    off = node[1]+s*16+(step if phase=="next" else 0)
                    rhs = ir.rhs(("load",off),j,True)
                    emit(f"uint8x16_t {phase}{name} = {rhs};",12 if phase=="cur" else 16)

    def issue(indent):
        slots = plan.order
        rows = range(len(b.code))
        events = ([(s,j) for j in rows for s in slots] if plan.interleave else
                  [(s,j) for s in slots for j in rows])
        for s,j in events:
            node = b.code[j]
            name = "v"+str(key(s,j))
            if node[0]=="load":
                offset = 16*s+node[1]
                rhs = "cur"+name if plan.pipeline else ir.rhs(("load",offset),j,True)
            else:
                rhs = ir.rhs(ir.map_args(node,lambda i:key(s,i)),j,True)
            emit(f"uint8x16_t {name} = {rhs};",indent)
            if node[0]=="delay":
                emit(f"d{j} = v{key(s,node[2])};",indent)
        for s in slots:
            for j,(mode,r) in enumerate(b.sinks):
                op = f"{ir.REDUCE[mode]}(v{key(s,r)})"
                if mode=="sum":
                    emit(f"r{j} += {op};",indent)
                else:
                    sym = "<" if mode=="minimum" else ">"
                    emit(f"if ({op} {sym} r{j}) r{j} = {op};",indent)

    if plan.pipeline:
        emit(f"if (end >= {step}) {{",8)
        buffer("cur")
        emit(f"while (end - i >= {2*step}) {{")
        buffer("next")
        issue(16)
        buffer("rotate")
        emit(f"i += {step};",16)
        emit("}")
        issue(12)
        emit(f"i += {step};")
    else:
        emit(f"for (; end - i >= {step}; i += {step}) {{",8)
        issue(12)
    emit("}",8)
    start = text.index("        for (; end - i >= 16;")
    return text[:start]+"\n".join(out)+"\n"+text[start:]


def witness(a,b,q):
    return f"""import ScanLibrary
open CLean.Scan
def original : Program := {prove.program(a)}
def graph : Pass := {prove.program([b])[1:-1]}
def plan : Tiles.Plan := {q.lean()}

theorem accepted : Tiles.Contract requested inputC outputC := by
  apply Tiles.certify requested inputC outputC original graph plan []
  · first | decide +kernel | fail "scalar C round trip"
  · first | decide +kernel | fail "invalid scalar graph"
  · first | decide +kernel | fail "independent goal mismatch"
  · first | decide +kernel | fail "invalid tile extent"
  · first | decide +kernel | fail "tile omits or duplicates a block"
  · first | decide +kernel | fail "reordered history update"
  · first | decide +kernel | fail "out of bounds load, guard or register"
  · rfl
  · first | decide +kernel | fail "changed output expression"
  · first | decide +kernel | fail "scheduled C round trip"
"""


def recipe(src):
    prove.recipe(src)
    path = src/"run.clean"
    recipe = path.read_text().replace("CLean.Scan.Contract","CLean.Scan.Tiles.Contract")
    requirements = ("require CLean.Scan.Tiles progress historyOrder bufferLoad lookahead guards "
                    "interleaving stream registers delayEvents partialBound reorder tiled "
                    "pipeline equivalent privateRegister certify\n")
    path.write_text(recipe.replace("audit\n",requirements+"audit\n",1))


def prepare(root, inputs, reach, a, b, plan):
    src = root/"input"
    src.mkdir(parents=True)
    for name,data in inputs.items():
        (src/name).write_bytes(data)
    (src/"kernel.h").write_text(render(reach,b,plan))
    (src/"Proposal.lean").write_text(witness(a,b,plan))
    recipe(src)
    return src


class Scan:
    def __init__(self, project, plans):
        self.owner = capture(project)
        self.reach,self.a,self.b = parse(self.owner)
        self.pool = candidates(self.b,plans)
        self.header = render(self.reach,self.b,BASE).encode()
        self.flags = agent.flags(self.a)

    def prepare(self, root, q):
        return prepare(root,self.owner,self.reach,self.a,self.b,q)
