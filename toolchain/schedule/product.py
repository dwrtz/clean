"""Untrusted loop-order proposals for a uint8 × uint8 → uint64 product."""
from dataclasses import dataclass
from itertools import permutations

from tiles import HERE, agent, check, prove
from optimize import FLAGS


@dataclass(frozen=True)
class Order:
    axes: str

    def lean(self):
        return "["+", ".join("."+a for a in self.axes)+"]"

    def render(self):
        extents = {"i":"rows", "j":"cols", "k":"inner"}
        lines = ["#include <stddef.h>", "#include <stdint.h>", "",
                 "static inline void product(size_t rows, size_t cols, size_t inner,",
                 "        const uint8_t *a, const uint8_t *b, uint64_t *out) {",
                 "    for (size_t h = 0; h < rows*cols; ++h) out[h] = 0;"]
        pad = "    "
        for v in self.axes:
            lines.append(pad+f"for (size_t {v} = 0; {v} < {extents[v]}; ++{v}) {{")
            pad += "    "
        lines.append(pad+"out[i*cols+j] += (uint64_t)a[i*inner+k] * b[k*cols+j];")
        for _ in self.axes:
            pad = pad[:-4]
            lines.append(pad+"}")
        return "\n".join(lines)+"\n}\n"

    def witness(self):
        return f"""import MatrixLibrary
open CLean.Product

theorem accepted : Contract requested inputC outputC := by
  apply certify requested inputC outputC {self.lean()}
  · first | rfl | fail "wrong scalar specification"
  · first | decide +kernel | fail "scalar C round trip"
  · first | decide +kernel | fail "axes must form a permutation"
  · first | decide +kernel | fail "matrix C round trip"
"""


def recipe(src):
    prove.recipe(src)
    path = src/"run.clean"
    pins = path.read_text().split("module ",1)[0]
    path.write_text(pins+"""module MatrixLibrary.lean
append Library.lean
append Goal.lean
source inputC scalar.h
source outputC kernel.h
require CLean.Grid interchange totalPerm
require CLean.Product pointBounds address separate zeroed exactDot noWrap projected outputSize memory sound certify
audit

module Proposal.lean
append Proposal.lean
oblige accepted CLean.Product.Contract requested inputC outputC
audit
""")


class Product:
    def __init__(self, project, plans):
        owner = {f:(project/f).read_bytes() for f in (*agent.PROJECT,"test.c")}
        kernel = (HERE/"Product.lean").read_bytes()
        check(kernel.startswith(b"import Grid\n"), "unexpected matrix library import")
        owner["Library.lean"] = (HERE/"Grid.lean").read_bytes()+kernel.split(b"\n",1)[1]
        self.owner = owner
        self.header = Order("ijk").render().encode()
        check(self.header==owner["scalar.h"], "unsupported matrix reference")
        self.flags = [*FLAGS,"-mcpu=native"]
        self.pool = {"incumbent":Order("ijk")}
        for q in plans or ["".join(p) for p in permutations("ijk") if p!=tuple("ijk")]:
            check(sorted(q)==list("ijk") and q!="ijk" and q not in self.pool,
                  "expected a distinct permutation of ijk")
            self.pool[q] = Order(q)

    def prepare(self, root, q):
        src = root/"input"
        src.mkdir(parents=True)
        for name,data in self.owner.items():
            (src/name).write_bytes(data)
        (src/"kernel.h").write_text(q.render())
        (src/"Proposal.lean").write_text(q.witness())
        recipe(src)
        return src
