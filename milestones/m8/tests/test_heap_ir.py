"""Generic ownership probes for schema 2. Bad paths only run in the model."""
from copy import deepcopy
import unittest

from core import frontend, ir

HEADER = "#include <stddef.h>\n#include <stdbool.h>\n"
PREFACE = HEADER + frontend.HEAP_DECLS + """
typedef struct { size_t *data; size_t tag; } Box;
/*@ contract Probe.operation; @*/
bool probe(Box *b, size_t n) {
"""
ALLOC = "size_t *p = cl_alloc(n);"
BORROW = "size_t *a = b->data;"
FREE = "cl_free(b->data);"
CLEAR = "b->data = 0;"
MOVE = "b->data = p;"
REPLACE = ALLOC + """
    if (p == 0) return false;
    cl_copy(p, b->data, b->tag);
    cl_free(b->data);
    b->data = p;
"""


def probe(code):
    return frontend.extract((PREFACE + code + " return true;\n}\n").encode())


def inputs(words=None, tag=1, n=3):
    return {"b.data": [41, 42] if words is None else words, "b.tag": tag, "n": n}


class TestHeapIR(unittest.TestCase):
    def test_schema1(self):
        plain = HEADER + "/*@ contract Probe.id; @*/\nsize_t ident(size_t x) { return x; }\n"
        unit = frontend.extract(plain.encode())
        self.assertEqual(unit["schema"], 1)
        self.assertEqual(ir.run(unit, "ident", {"x": 9}), ({"x": 9}, 9))

    def test_replacement_and_denial(self):
        unit = probe(REPLACE)
        data = inputs()
        state, ok = ir.run(unit, "probe", data, epoch=42)
        self.assertIs(ok, True)
        self.assertEqual(state, {**inputs([41, 0, 0]), "$issued":44, "$released":43, "$live":[44]})
        state, ok = ir.run(unit, "probe", data, epoch=42, permit=False)
        self.assertIs(ok, False)
        self.assertEqual(state, {**inputs(), "$issued":43, "$released":42, "$live":[43]})
        self.assertEqual(data, inputs())

    def test_null_owner_and_zero_copy(self):
        state, ok = ir.run(probe(BORROW + REPLACE), "probe", inputs([], 0))
        self.assertIs(ok, True)
        self.assertEqual(state, {**inputs([0]*3, 0), "$issued":1, "$released":0, "$live":[1]})
        self.assertRaises(ir.Fault, ir.run, probe(BORROW+"b->tag = a[0];"), "probe", inputs([]))

    def test_release_and_clear(self):
        unit = probe(FREE + CLEAR + FREE)
        for data, count in [(inputs(), 6), (inputs([]), 5)]:
            state, ok = ir.run(unit, "probe", data, epoch=5)
            self.assertIs(ok, True)
            self.assertEqual(state, {**inputs([]), "$issued":count, "$released":count, "$live":[]})
        self.assertIs(ir.run(probe(FREE + FREE), "probe", inputs([]))[1], True)

    def test_borrow_and_fresh_access(self):
        code = BORROW + ALLOC + """
          if (p != 0) {
            b->data[0] = 77;
            p[1] = a[0];
            cl_copy(p, b->data, 1);
            b->tag = p[1];
            cl_free(b->data);
            b->data = p;
          } else return false;
        """
        unit = probe(code)
        data = inputs()
        state, ok = ir.run(unit, "probe", data)
        self.assertIs(ok, True)
        self.assertEqual(state["b.data"], [77, 77, 0])
        self.assertEqual(state["b.tag"], 77)
        self.assertEqual(data, inputs())
        self.assertIs(ir.run(unit, "probe", data, permit=False)[1], False)

    def test_stale_after_replacement(self):
        # Even equal-sized, equal-content replacements have different identities.
        data = inputs(tag=2, n=2)
        code = BORROW + REPLACE + "b->tag = a[0];"
        with self.assertRaisesRegex(ir.Fault, "dead pointer"):
            ir.run(probe(code), "probe", data)
        self.assertEqual(data, inputs(tag=2, n=2))

    def test_illegal_lifetime_operations(self):
        for code in [
            FREE, FREE + FREE + CLEAR, FREE + BORROW + CLEAR,
            FREE + "b->tag = b->data[0];" + CLEAR, CLEAR, ALLOC,
            ALLOC + MOVE, REPLACE + "p[0] = 1;", REPLACE + "if (p == 0) return false;",
            FREE + ALLOC + "cl_copy(p, b->data, 0);" + MOVE,
        ]:
            with self.subTest(code=code):
                self.assertRaises(ir.Fault, ir.run, probe(code), "probe", inputs())
        self.assertRaises(ir.Fault, ir.run, probe(ALLOC + MOVE), "probe", inputs([]), permit=False)

    def test_bounds_and_host_limit(self):
        unit = probe(REPLACE)
        limit = ir.U64_MAX // 8
        for n in (0, limit+1):
            for allow in (True, False):
                self.assertRaises(ir.Fault, ir.run, unit, "probe", inputs(n=n), permit=allow)
        self.assertIs(ir.run(unit, "probe", inputs(n=limit), permit=False)[1], False)
        with self.assertRaisesRegex(ir.Fault, "materialization"):
            ir.run(unit, "probe", inputs(n=limit))
        for tag, n in [(3, 3), (2, 1)]:
            self.assertRaises(ir.Fault, ir.run, unit, "probe", inputs(tag=tag, n=n))
        self.assertRaises(ir.Fault, ir.run, probe(ALLOC + "p[n] = 0;" + FREE + MOVE), "probe", inputs())

    def test_bad_ir(self):
        template = probe(BORROW + REPLACE)
        ir.validate(template)
        for mutate in [
            lambda f: f["ptrs"].reverse(),
            lambda f: f["ptrs"].append({"name":"n", "type":"alias"}),
            lambda f: f["body"].insert(0, f["body"][0]),
            lambda f: f["body"].pop(1),
            lambda f: f["body"][2]["cond"].update(name="a"),
            lambda f: f["body"][3].update(src="a"),
            lambda f: f["body"][3].update(name="a"),
            lambda f: f["body"][4].update(name="p"),
            lambda f: f["body"][5].update(src="a"),
        ]:
            unit = deepcopy(template)
            mutate(unit["functions"][0])
            self.assertRaises(ir.Invalid, ir.validate, unit)
        unit = probe(BORROW + "b->data[0] = 0;")
        unit["functions"][0]["body"][1]["name"] = "a"
        self.assertRaises(ir.Invalid, ir.validate, unit)

    def test_allocation_structure(self):
        unit = probe(ALLOC + "size_t *q = cl_alloc(n);")
        self.assertRaises(ir.Invalid, ir.validate, unit)
        unit = probe("while (n > 0) {" + ALLOC + " n = n - 1; }")
        self.assertRaises(ir.Invalid, ir.validate, unit)

    def test_definite_assignment(self):
        unit = probe("if (n > 0) {" + ALLOC + "} b->tag = n;")
        f = unit["functions"][0]
        f["body"][1]["value"] = dict(at=0, op="load", name="p", type="u64",
                                     index=dict(at=0,op="lit",value=0,type="u64"))
        self.assertRaises(ir.Invalid, ir.validate, unit)
