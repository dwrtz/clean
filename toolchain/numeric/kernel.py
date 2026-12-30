"""Canonical scalar reader, untrusted search, and public CLean obligations."""
from dataclasses import dataclass
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"schedule"))
import tune
from tiles import agent, check, prove
from optimize import FLAGS


MODULES = ["../schedule/Grid.lean","Domain.lean","Plan.lean","Emit.lean",
           "Trace.lean","Rounding.lean","Meaning.lean","Contract.lean"]


def library(modules):
    parts = ["import Init\n"]
    for mod in modules:
        text = (HERE/mod).read_text()
        check(text.startswith("import "), "unexpected library import")
        parts.append(re.sub(r"\A(?:import [^\n]+\n)+","",text))
    return "\n".join(parts)


@dataclass(frozen=True)
class Spec:
    mode: str
    outer: tuple
    x: int
    sums: tuple
    k: int
    a: tuple
    b: tuple

    def lean(self):
        def terms(us):
            return prove.seq(f"⟨{i}, {j}, {str(r).lower()}⟩" for i,j,r in us)
        return (f"⟨.{self.mode}, {list(self.outer)}, {self.x}, {list(self.sums)}, "
                f"{self.k}, {terms(self.a)}, {terms(self.b)}⟩")

    def contiguous(self, us):
        lane = [u for u in us if u[0]==self.x]
        return not lane or lane==[(self.x,0,False)]

    def shareable(self):
        return all(i not in self.outer for i,_,_ in self.b)


def parse_scalar(text):
    def loops(body):
        return tuple(map(int, re.findall(r"for \(size_t i([0-9]+) = 0;",body)))

    def terms(var):
        # Nested stride subscripts only occur at the end of a term.
        refs = re.findall(r"\b"+var+r"\[((?:[ds]\[[0-9]+\]|[^\[\]\n])*)\]",text)
        check(len(refs)==1, f"expected one read of {var}")
        us = []
        for expr in refs[0].split(" + "):
            m = re.fullmatch(r"(?:i([0-9]+)|\(d\[([0-9]+)\] - 1 - i\2\))(?: \* s\[([0-9]+)\])?",expr)
            check(m, "unsupported subscript "+expr)
            us.append((int(m[1] or m[2]),0 if m[3] is None else int(m[3])+1,m[2] is not None))
        return tuple(us)

    head,sep,tail = text.partition(" acc = 0;")
    outputs, sums = loops(head), loops(tail)
    check(sep and outputs and sums and outputs+sums==tuple(range(len(outputs+sums))),
          "expected canonical loops with independent outputs followed by reductions")
    kind = "binary32" if head.endswith("float") else "squared" if "int32_t diff" in tail else "dot"
    spec = Spec(kind, outputs[:-1], outputs[-1], sums[:-1], sums[-1], terms("a"), terms("b"))
    check(all(i<=spec.k and st<=2*(spec.k+1) for i,st,_ in spec.a+spec.b),
          "unknown dimension or stride")
    return spec


def indices(arg):
    check(re.fullmatch(r"[0-9]+(?:,[0-9]+)*", arg), "expected axis indices")
    return tuple(map(int,arg.split(",")))


@dataclass(frozen=True)
class Schedule:
    edits: tuple

    def lean(self):
        return prove.seq(self.edits)


def parse_plan(spec, text, validate=True):
    edits = []
    w = 1
    cols = depth = 0
    pack = vec = False
    for token in text.split("+"):
        name,_,arg = token.partition("=")
        if name in ("rows","reduce"):
            axes = indices(arg)
            if validate:
                expect = spec.outer if name=="rows" else spec.sums
                check(sorted(axes)==sorted(expect),"invalid axis permutation")
                check(name=="rows" or spec.mode!="binary32" or axes==expect,
                      "binary32 reduction order is fixed")
            edits.append(f".{name} {list(axes)}")
        elif name=="tile":
            check(re.fullmatch("[0-9]+x[0-9]+",arg),"expected tile=columnsxdepth")
            cols,depth = map(int,arg.split("x"))
            edits.append(f".tile {cols} {depth}")
        elif name=="reg":
            check(re.fullmatch("[0-9]+",arg),"expected register width")
            w = int(arg)
            edits.append(f".registers {w}")
        elif token in ("neon","pack","pipe"):
            pack |= token=="pack"
            vec |= token=="neon"
            edits.append({"neon":".vector","pack":".panel","pipe":".pipeline"}[token])
        else:
            raise ValueError("unsupported edit "+token)
        if validate:
            check(1<=w<=16 and 0<=cols<=256 and 0<=depth<=128 and cols*depth<=4096 and
                  bool(cols)==bool(depth) and cols%w==0, "invalid tile or register width")
            check(not pack or (cols and spec.shareable()),"panel depends on an inner row")
            check(not vec or (w%(4 if spec.mode=="binary32" else 8)==0 and spec.contiguous(spec.a)
                              and (pack or spec.contiguous(spec.b))),"illegal SIMD access or width")
    return Schedule(tuple(edits))


def search(s):
    # Only graph facts reach the search. The generator and task sizes stay
    # with the owner. The same templates also work with repeated strides.
    vec = s.contiguous(s.a) and s.contiguous(s.b)
    reg = "reg=8+neon" if vec else "reg=4"
    pool = {"registers":"reg=4" if vec else "reg=2", "lanes":reg, "pipeline":reg+"+pipe"}
    panel = "tile=64x32"
    # Packing a broadcast just duplicates a scalar in every lane.
    packed = bool(s.outer) and s.shareable() and any(i==s.x for i,_,_ in s.b)
    if packed:
        panel += "+pack"
    if s.contiguous(s.a) and (packed or s.contiguous(s.b)):
        panel += "+reg=16+neon"
    else:
        panel += "+reg=4"
    pool["blocked"] = panel
    changes = []
    if len(s.outer)>1:
        changes.append("rows="+",".join(map(str,reversed(s.outer))))
    if len(s.sums)>1 and s.mode!="binary32":
        changes.append("reduce="+",".join(map(str,reversed(s.sums))))
    pool["reordered" if changes else "combined"] = "+".join([*changes,panel,"pipe"])
    return pool


def generate(s, plans):
    # The Lean evaluator prints C from data only. No candidate-supplied
    # syntax is evaluated. clean verify separately checks the saved bytes.
    code = [library(MODULES[:4]),"open CLean.Numeric", "def model : Spec := "+s.lean()]
    for q in plans:
        code.append("#eval IO.println (C.render model (List.foldl change (base model) "
                    +q.lean()+') ++ "___END___")')
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)/"Generate.lean"
        path.write_text("\n".join(code)+"\n")
        p = subprocess.run([os.environ.get("LEAN","lean"),"-j2","-DwarningAsError=true",str(path)],
                           capture_output=True,text=True,timeout=90)
        check(p.returncode==0, (p.stdout+p.stderr)[-1500:])
    parts = p.stdout.split("___END___\n")
    check(len(parts)==len(plans)+1 and not parts[-1], "unexpected printer output")
    return [part.encode() for part in parts[:-1]]


def witness(s,q):
    return f"""import NumericLibrary
open CLean.Numeric
def parsed : Spec := {s.lean()}
def edits : List Edit := {q.lean()}

theorem accepted : Contract requested inputC outputC := by
  apply certify requested inputC outputC parsed edits
  · first | decide +kernel | fail "scalar graph differs from owner"
  · first | decide +kernel | fail "invalid layout"
  · first | decide +kernel | fail "scalar C round trip"
  · first | decide +kernel | fail "illegal scheduling step"
  · first | decide +kernel | fail "scheduled C round trip"
"""


def recipe(src):
    prove.recipe(src)
    path = src/"run.clean"
    pins = path.read_text().split("module ",1)[0]
    path.write_text(pins+"""module NumericLibrary.lean
append Library.lean
append Goal.lean
source inputC scalar.h
source outputC kernel.h
require CLean.Grid interchange totalPerm
require CLean.Numeric.Float32 ties halfUlp forward
require CLean.Numeric boundedRead destinations flattenBands interval vectorWindow scalarText registerSlot pieces
require CLean.Numeric checked ordered hoist panelIndex laneAddress visitPerm disjointWrites pipeline lookahead
require CLean.Numeric reductionTrace readTrace sources memory reductionLength noWrap transform compose values coverage correct certify
audit

module Proposal.lean
append Proposal.lean
oblige accepted CLean.Numeric.Contract requested inputC outputC
audit
""")


class Numeric:
    def __init__(self, project, plans):
        self.owner = {f:(project/f).read_bytes() for f in (*agent.PROJECT,"shape.h") if f!="data.py"}
        self.owner["data.py"] = ((project/"data.py") if (project/"data.py").exists()
                                 else HERE/"data.py").read_bytes()
        self.owner["test.c"] = (HERE/"test.c").read_bytes()
        self.owner["Library.lean"] = library(MODULES).encode()
        self.owner["engine.json"] = (json.dumps(engine(),sort_keys=True)+"\n").encode()
        self.header = self.owner["scalar.h"]
        self.spec = parse_scalar(self.header.decode())
        choices = {f"plan{i}":p for i,p in enumerate(plans)} if plans else search(self.spec)
        self.pool = {"incumbent":Schedule(())}
        for key,text in choices.items():
            schedule = parse_plan(self.spec,text)
            check(schedule not in self.pool.values(),"duplicate schedule")
            self.pool[key] = schedule
        keys = list(self.pool.values())
        self.sources = dict(zip(keys,generate(self.spec,keys)))
        check(self.sources[keys[0]]==self.header,"unsupported scalar C or noncanonical layout")
        self.flags = [*FLAGS,"-mcpu=native","-fno-fast-math","-ffp-contract=off"]

    def prepare(self,root,q):
        src = root/"input"
        src.mkdir(parents=True)
        for name,data in self.owner.items():
            (src/name).write_bytes(data)
        header = self.sources[q] if q in self.sources else generate(self.spec,[q])[0]
        (src/"kernel.h").write_bytes(header)
        (src/"Proposal.lean").write_text(witness(self.spec,q))
        recipe(src)
        return src


def engine():
    return {f:prove.digest(HERE/f) for f in [*MODULES,"kernel.py","opt.py","test.c","data.py"]}


def frozen():
    agent.frozen()
    manifest = json.loads((HERE/"frozen.json").read_text())
    check(manifest==dict(numeric=engine(),schedule=tune.machine(),scan=agent.machine()),
          "optimizer differs from the pre-transfer freeze")


tune.PROJECTS["numeric"] = Numeric
