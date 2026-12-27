"""Schema 3 checks using independent owner slots and small C probes."""
from copy import deepcopy
import unittest

from core import frontend, ir

HEAD = "#include <stddef.h>\n#include <stdbool.h>\n" + frontend.HEAP_DECLS + """
typedef struct { size_t *a; size_t *b; size_t *c; } Fields;
/*@ contract Probe.try; @*/
bool probe(Fields *s, size_t n) {
"""
BODY = """
    size_t *p = cl_alloc(n);
    if (p == 0) return false;
    size_t *old = s->a;
    size_t *q = cl_alloc(n);
    if (q == 0) {
        cl_free(p);
        return false;
    }
    cl_copy(p, s->b, 1);
    cl_copy(q, s->a, 1);
    cl_free(s->b);
    s->b = p;
    s->b[1] = old[0];
    cl_free(s->a);
    s->a = q;
"""


def probe(body):
    return frontend.extract((HEAD + body + " return true;\n}\n").encode())


def args():
    return {"s.a":[3], "s.b":[4], "s.c":[5], "n":2}


class MultiIRTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.unit = probe(BODY)
        ir.validate(cls.unit)

    def test_bindings(self):
        fn = self.unit["functions"][0]
        self.assertEqual(list(ir.bindings(fn).items()), [("p","s.b"), ("old","s.a"), ("q","s.a")])

    def test_global_generations(self):
        data = args()
        state, result = ir.run(self.unit, "probe", data, epoch=20)
        self.assertIs(result, True)
        self.assertEqual(state, {"s.a":[3,0], "s.b":[4,3], "s.c":[5], "n":2,
                                 "$issued":25, "$released":22, "$live":[23,24,25],
                                 "$ids":{"s.a":25, "s.b":24, "s.c":23}})
        self.assertEqual(data, args())

    def test_failure_paths(self):
        for bits in (False, (False,False), (False,True), (True,False)):
            state, result = ir.run(self.unit, "probe", args(), permit=bits)
            cancelled = int(bits == (True,False))
            self.assertIs(result, False)
            self.assertEqual(state, {**args(), "$issued":3+cancelled, "$released":cancelled,
                                     "$live":[1,2,3], "$ids":{"s.a":1, "s.b":2, "s.c":3}})

    def test_skipped_site_keeps_its_bit(self):
        unit = probe("""
            if (n > 0) {
                size_t *p = cl_alloc(1);
                if (p != 0) { cl_free(s->b); s->b = p; }
            }
            size_t *q = cl_alloc(1);
            if (q == 0) return false;
            cl_free(s->a);
            s->a = q;
        """)
        data = {**args(), "n":0, "s.b":[]}
        state, ok = ir.run(unit, "probe", data, permit=(False,True))
        self.assertIs(ok, True)
        self.assertEqual(state["$ids"], {"s.a":3, "s.b":0, "s.c":2})
        self.assertIs(ir.run(unit, "probe", data, permit=(True,False))[1], False)

    def test_wrong_permits_and_aliasing(self):
        for bits in ((True,), (), (True,False,True), (0,1), [True,True]):
            self.assertRaises(ir.Fault, ir.run, self.unit, "probe", args(), permit=bits)
        data = args()
        data["s.a"] = data["s.b"]
        self.assertRaises(ir.Fault, ir.run, self.unit, "probe", data)

    def test_static_constraints(self):
        for old, new in [
            ("s->a = q;", ""), ("s->b = p;", "s->a = p;"),
            ("s->b = p;", "if (n > 0) s->b = p; else s->b = p;"),
            ("cl_copy(q, s->a,", "cl_copy(q, s->c,"),
            ("size_t *p = cl_alloc(n);", "while (n > 0) {size_t *other = cl_alloc(n); s->c = other;} size_t *p = cl_alloc(n);"),
        ]:
            with self.subTest(replacement=new):
                self.assertRaises(ir.Invalid, ir.validate, probe(BODY.replace(old,new)))
        bad = deepcopy(self.unit)
        bad["functions"][0]["body"][4]["yes"][0]["name"] = "old"
        self.assertRaises(ir.Invalid, ir.validate, bad)

    def test_discard_requires_live_temporary(self):
        for replacement in ("", "cl_free(q);", "cl_free(p); cl_free(p);",
                            "cl_free(p); p[0] = 0;", "cl_free(p); if (p == 0) return true;"):
            code = probe(BODY.replace("cl_free(p);", replacement))
            ir.validate(code)
            self.assertRaises(ir.Fault, ir.run, code, "probe", args(), permit=(True,False))
        self.assertRaises(ir.Fault, ir.run, probe(BODY+"cl_free(q);"), "probe", args())

    def test_released_alias_and_unclosed_owner(self):
        for op in ("s->b[1] = old[0];", "cl_free(s->c);"):
            self.assertRaises(ir.Fault, ir.run, probe(BODY+op), "probe", args())

    def test_teardown(self):
        unit = probe("".join(f"cl_free(s->{k}); s->{k} = 0;" for k in "cab"))
        state, ok = ir.run(unit, "probe", {**args(), "s.a":[]}, permit=(), epoch=5)
        self.assertIs(ok, True)
        self.assertEqual((state["$issued"], state["$released"], state["$live"]), (7,7,[]))
        self.assertEqual(state["$ids"], {"s.a":0, "s.b":0, "s.c":0})
