"""Synthetic C17 programs for the Clang frontend and independent IR checker."""
import unittest

from core import frontend, ir


HEAD = "#include <stddef.h>\n#include <stdbool.h>\n"
MARK = "/*@ contract Probe.scalar; @*/\n"
MIXED = HEAD + """typedef struct { size_t x; const size_t *a; size_t *b; } R;

/*@ contract Probe.first; @*/
bool first(R *r, size_t *p, const size_t *q, size_t n) {
    size_t i = 0;
    if (n == 0 || !(r->x >= n && q[0] != 0)) return false;
    while (i < n) {
        p[i] = r->a[i] + 1;
        r->b[i] = p[i] / q[0];
        i = i + 1;
    }
    if (n > 2) { r->x = i; } else r->x = 0;
    return true;
}

/*@ contract Probe.second; @*/
size_t second(size_t x, size_t y) {
    x = x * 5;
    return (x - 2) % (y + 1);
}
"""


def scalar(body, ret="size_t", args="size_t x"):
    return HEAD + MARK + f"{ret} f({args}) {{ {body} }}\n"


class FrontendTests(unittest.TestCase):
    def read(self, src):
        unit = frontend.extract(src.encode())
        ir.validate(unit)
        return unit

    def reject(self, src):
        with self.subTest(source=src):
            with self.assertRaises(frontend.Rejected) as err:
                frontend.extract(src.encode())
            self.assertIsInstance(err.exception.at, int)
            self.assertTrue(0 <= err.exception.at <= len(src))
            self.assertIn(f"byte {err.exception.at}:", str(err.exception))

    def test_mixed_unit(self):
        unit = self.read(MIXED)
        first, second = unit["functions"]
        self.assertEqual([first["contract"], second["contract"]], ["Probe.first", "Probe.second"])
        self.assertEqual(first["locals"], ["i"])
        self.assertEqual(ir.slots(unit, first), {"r.x": "u64", "r.a": "ro", "r.b": "rw",
                                                 "p": "rw", "q": "ro", "n": "u64", "i": "u64"})
        _, branch, loop, _, _ = first["body"]
        self.assertEqual(branch["at"], MIXED.index("if (n =="))
        self.assertEqual(branch["yes"][0]["value"]["at"], MIXED.index("false;"))
        self.assertEqual(loop["body"][1]["name"], "r.b")
        self.assertEqual(loop["body"][1]["value"]["op"], "/")
        self.assertEqual(ir.run(unit, "second", {"x": 6, "y": 4})[1], 3)
        args = {"r.x": 3, "r.a": [3, 5, 9], "r.b": [0]*3, "p": [0]*3, "q": [2], "n": 3}
        state, result = ir.run(unit, "first", args)
        self.assertIs(result, True)
        self.assertEqual(state["r.b"], [2, 3, 5])
        self.assertIs(ir.run(unit, "first", {**args, "n": 0, "q": []})[1], False)

    def test_expression_types(self):
        for body, ret, args, inputs, expected in [
            ("return 18446744073709551615UL;", "size_t", "void", {}, 2**64-1),
            ("return (true);", "bool", "void", {}, True),
            ("return x < 4 && x <= 3;", "bool", "size_t x", {"x": 2}, True),
            ("return (p)[(x)];", "size_t", "size_t x, const size_t *p", {"x": 0, "p": [7]}, 7),
            ("while (x > 1) x = x - 1; return x;", "size_t", "size_t x", {"x": 3}, 1),
        ]:
            with self.subTest(body=body):
                unit = self.read(scalar(body, ret, args))
                self.assertIsNone(unit["record"])
                actual = ir.run(unit, "f", inputs)[1]
                self.assertIs(type(actual), type(expected))
                self.assertEqual(actual, expected)

    def test_source_boundary(self):
        src = scalar("return x;")
        for prefix in ["#define X 1", "%:define X 1", "/* discarded */", "size_t g;",
                       "typedef size_t T;", "_Pragma(\"once\")", "__attribute__((noinline))"]:
            self.reject(src.replace(MARK, MARK + prefix + "\n"))
        self.reject(src.replace(MARK, ""))
        self.reject(src.replace("return", MARK + "return"))
        self.reject(MIXED.replace("Probe.second", "Probe.first"))
        self.reject(MIXED.replace("size_t *p", "size_t p[(r->x = 0, 1)]"))
        self.reject(MIXED.replace("size_t *p", "size_t *restrict p"))
        self.reject(MIXED.replace("p[i] =", "q[i] ="))
        self.reject(MIXED.replace("p[i] =", "r->a[i] ="))
        self.reject(MIXED.replace("p[i] =", "*(p+i) ="))
        self.reject(scalar("return x;", args="unsigned long x"))
        self.reject(scalar("return x;", args="size_t x, ..."))

    def test_unsupported_expressions(self):
        for expr in ["0x10", "010", "-1", "1+2", "x & 1", "x << 3", "x | 1", "x++",
                     "(x = 1)", "f(x)", "sizeof(x)", "x > 0", "true", "(size_t)x",
                     "(x, x)", "x ? 1 : 2", "(unsigned long)1"]:
            self.reject(scalar(f"return {expr};"))
        for expr in ["1", "x"]:
            self.reject(scalar(f"return {expr};", ret="bool"))

    def test_declarations_and_control(self):
        for modifier in ["static", "volatile", "register", "const"]:
            self.reject(scalar(f"{modifier} size_t y = 0; return y;"))
        for body in ["size_t y; return x;", "size_t y = y; return y;",
                     "if (true) {size_t x = 0;} return x;",
                     "if (true) {size_t y = 1;} else {size_t y = 2;} return x;",
                     "for (;;) {return x;}", "while (true) {break;} return x;",
                     "x++; return x;", "x += 1; return x;", "if (x) return x; return 1;",
                     "if (x > 1) return x;", "while (true) {return x;}"]:
            self.reject(scalar(body))
