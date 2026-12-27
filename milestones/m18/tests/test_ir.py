"""End-to-end C extraction and independent IR checks on small synthetic programs."""
from copy import deepcopy
import operator
import unittest

from core.frontend import extract, Rejected
from core.ir import Fault, Invalid, run, slots, validate

MAX = (1 << 64) - 1
OPS = {"+": operator.add, "-": operator.sub, "*": operator.mul,
       "/": operator.floordiv, "%": operator.mod, "<": operator.lt,
       "<=": operator.le, ">": operator.gt, ">=": operator.ge,
       "==": operator.eq, "!=": operator.ne}
HEADER = "#include <stddef.h>\n#include <stdbool.h>\n"
FILL = """/*@ contract Probe.fill; @*/
size_t fill(size_t *dst, size_t n, size_t value) {
    size_t i = 0;
    while (i < n) {
        dst[i] = value;
        i = i + 1;
    }
    return i;
}
"""
PROBES = """
/*@ contract Probe.guarded; @*/
bool guarded(const size_t *p, size_t n) {
    return n == 0 || (p[0] != 0 && !(n / p[0] == 0));
}
/*@ contract Probe.copy; @*/
size_t copy(size_t *dst, const size_t *src) {
    dst[0] = src[0];
    return dst[0];
}
/*@ contract Probe.loops; @*/
bool loops(size_t a, size_t b) {
    while (a > 0) a = a - 1;
    while (b > 0) {
        while (b == 2) return false;
        b = b - 1;
    }
    return true;
}
"""


class TestIR(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        arithmetic = ""
        for i, op in enumerate(OPS):
            ty = "size_t" if op in "+-*/%" else "bool"
            arithmetic += (f"/*@ contract Probe.f{i}; @*/\n"
                           f"{ty} f{i}(size_t x, size_t y) {{ return x {op} y; }}\n")
        cls.unit = extract((HEADER + FILL + PROBES + arithmetic).encode())
        validate(cls.unit)

    def test_fill(self):
        self.assertEqual(list(slots(self.unit, self.unit["functions"][0])), ["dst", "n", "value", "i"])
        for n in range(5):
            data = dict(dst=[7]*4, n=n, value=MAX)
            state, result = run(self.unit, "fill", data, fuel=n+1)
            self.assertEqual(state, dict(data, dst=[MAX]*n + [7]*(4-n), i=n))
            self.assertEqual(result, n)
            self.assertEqual(data["dst"], [7]*4)
            with self.assertRaises(Fault):
                run(self.unit, "fill", data, fuel=n)

    def test_word_boundaries(self):
        words = [0, 1, 2, 255, 1 << 32, 1 << 63, MAX-1, MAX]
        for i, (op, calc) in enumerate(OPS.items()):
            for x in words:
                for y in words:
                    with self.subTest(x=x, op=op, y=y):
                        args = (self.unit, f"f{i}", dict(x=x, y=y), 0)
                        expected = None if op in ("/", "%") and not y else calc(x, y)
                        if expected is None or not 0 <= expected <= MAX:
                            self.assertRaises(Fault, run, *args)
                        else:
                            _, result = run(*args)
                            self.assertIs(type(result), type(expected))
                            self.assertEqual(result, expected)

    def test_short_circuit(self):
        for p, n, expected in [([], 0, True), ([0], 1, False), ([2], 1, False), ([1], 1, True)]:
            self.assertIs(run(self.unit, "guarded", dict(p=p, n=n), 0)[1], expected)
        self.assertRaises(Fault, run, self.unit, "guarded", dict(p=[], n=1))

    def test_depth_and_early_return(self):
        # Sibling loops share a depth. A nested guard consumes another unit.
        self.assertIs(run(self.unit, "loops", dict(a=1, b=2), 2)[1], False)
        self.assertRaises(Fault, run, self.unit, "loops", dict(a=0, b=2), 1)
        state, result = run(self.unit, "loops", dict(a=2, b=1), 3)
        self.assertIs(result, True)
        self.assertEqual(state, dict(a=0, b=0))

    def test_aliasing(self):
        buf = [4]
        self.assertRaises(Fault, run, self.unit, "copy", dict(src=buf, dst=buf))
        state, result = run(self.unit, "copy", dict(src=buf, dst=[4]))
        self.assertEqual(result, 4)
        self.assertIsNot(state["src"], buf)

    def test_fault_preserves_inputs(self):
        data = dict(dst=[2], n=2, value=9)
        self.assertRaises(Fault, run, self.unit, "fill", data)
        self.assertEqual(data["dst"], [2])

    def test_invalid_arguments(self):
        data = dict(dst=[0], n=1, value=9)
        for change in [dict(dst=[False]), dict(value=-1), dict(n=True), dict(dst=[MAX+1]), dict(i=1)]:
            self.assertRaises(Fault, run, self.unit, "fill", data | change)
        self.assertRaises(Fault, run, self.unit, "fill", {})

    def test_invalid_ir(self):
        for change in [
            lambda f: f["params"][0].update(type="ro"),
            lambda f: f["locals"].append("n"),
            lambda f: f["body"].pop(0),
            lambda f: f["body"].pop(),
            lambda f: f["body"][0]["value"].update(value=False),
            lambda f: f["body"][0]["value"].update(value=MAX+1),
            lambda f: f["body"][1]["cond"].update(type="u64"),
            lambda f: f["body"][1].update(at=True),
            lambda f: f["body"][-1]["value"].update(name="missing"),
            lambda f: f.update(contract="Probe.copy"),
            lambda f: f.update(extra=0),
        ]:
            unit = deepcopy(self.unit)
            change(unit["functions"][0])
            self.assertRaises(Invalid, validate, unit)

    def test_invalid_source(self):
        for old, new in [("/*@ contract Probe.fill; @*/", ""), ("i = i + 1", "i++"),
                         ("size_t *dst", "const size_t *dst")]:
            self.assertRaises(Rejected, extract, (HEADER + FILL.replace(old, new)).encode())
