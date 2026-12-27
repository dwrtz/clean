"""Synthetic schema selection, multi-owner extraction and denial schedule probes."""
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from core import frontend as fe


HEAD = "#include <stddef.h>\n#include <stdbool.h>\n"
HEAP = HEAD + fe.HEAP_DECLS
PROBE = HEAP + """
typedef struct { size_t *left; size_t x; size_t *right; } R;

/*@ contract Probe.change; @*/
bool change(R *r, size_t n, size_t *out) {
    size_t *saved = r->right;
    size_t *p = cl_alloc(n);
    if (p == 0) return false;
    size_t *q = cl_alloc(n);
    if (q == 0) {
        cl_free(p);
        return false;
    }
    cl_copy(q, r->left, r->x);
    cl_copy(p, r->right, r->x);
    if (r->x > 0) out[0] = saved[0];
    cl_free(r->left);
    r->left = q;
    cl_free(r->right);
    r->right = p;
    return true;
}

/*@ contract Probe.destroy; @*/
bool clear(R *r) {
    cl_free(r->right);
    r->right = 0;
    cl_free(r->left);
    r->left = 0;
    return true;
}
"""


def extract(s):
    return fe.extract(s.encode())


class MultiFrontendTests(unittest.TestCase):
    def test_schema_boundaries(self):
        body = """typedef struct { size_t k; size_t *words; } R;
/*@ contract Probe.read; @*/
size_t read_key(R *r) { return r->k; }
"""
        two = body.replace("size_t k;", "size_t *other; size_t k;")
        for header, text, schema, fields in [
            (HEAD, two, 1, ["rw", "u64", "rw"]),
            (HEAP, body, 2, ["u64", "owner"]),
            (HEAP, two, 3, ["owner", "u64", "owner"]),
        ]:
            with self.subTest(schema=schema):
                unit = extract(header + text)
                self.assertEqual(unit["schema"], schema)
                self.assertEqual([f["type"] for f in unit["record"]["fields"]], fields)
                self.assertEqual("ptrs" in unit["functions"][0], schema != 1)
        with self.assertRaises(fe.Rejected):
            extract(HEAP + body.replace("return r->k;", "size_t *p = cl_alloc(1); cl_free(p); return r->k;"))

    def test_discard_and_owner_bindings(self):
        unit = extract(PROBE)
        self.assertEqual(unit["schema"], 3)
        fn, clear = unit["functions"]
        self.assertEqual(fn["ptrs"], [dict(name="saved",type="alias"),
                                      dict(name="p",type="fresh"), dict(name="q",type="fresh")])
        body = fn["body"]
        self.assertEqual(body[0]["src"], "r.right")
        self.assertEqual(body[4]["yes"][0], dict(op="discard", name="p", at=PROBE.index("cl_free(p)")))
        self.assertEqual([(op["name"], op["src"]) for op in body if op["op"] == "copy"],
                         [("q","r.left"), ("p","r.right")])
        self.assertEqual([(op["name"], op["src"]) for op in body if op["op"] == "move"],
                         [("r.left","q"), ("r.right","p")])
        self.assertEqual(clear["ptrs"], [])
        self.assertEqual([(op["op"],op["name"]) for op in clear["body"][:-1]],
                         [("free","r.right"), ("clear","r.right"),
                          ("free","r.left"), ("clear","r.left")])

    def test_more_than_two_fields(self):
        src = PROBE.replace("size_t x;", "size_t *extra; size_t x;")
        src = src.replace("cl_free(r->left);", """size_t *third = cl_alloc(n);
    if (third == 0) { cl_free(q); cl_free(p); return false; }
    cl_free(r->extra);
    r->extra = third;
    cl_free(r->left);""", 1)
        src = src.replace("bool clear(R *r) {", "bool clear(R *r) { cl_free(r->extra); r->extra = 0;")
        fn = extract(src)["functions"][0]
        self.assertEqual([p["name"] for p in fn["ptrs"] if p["type"] == "fresh"], ["p","q","third"])
        cleanup = next(s["yes"] for s in fn["body"] if s["op"] == "if" and s["cond"].get("name") == "third")
        self.assertEqual([s["name"] for s in cleanup if s["op"] == "discard"], ["q","p"])

    def test_no_new_pointer_or_extern_forms(self):
        for old,new in [
            ("cl_free(p)", "cl_free(saved)"), ("cl_free(p)", "cl_free(out)"),
            ("cl_free(p)", "cl_free(0)"), ("cl_free(p)", "cl_free(p + 1)"),
            ("cl_free(p)", "cl_free(cl_alloc(n))"), ("r->left = q;", "r->left = r->right;"),
            ("r->left = q;", "r->left = saved;"), ("out[0] =", "saved[0] ="),
            ("size_t x;", "const size_t *read; size_t x;"),
            ("bool clear(R *r)", "bool clear(R *r, R *other)"),
            ("extern void cl_free(size_t *);", "extern void cl_free(void *);"),
            ("cl_free(p)", "cl_discard(p)"),
        ]:
            with self.subTest(new=new), self.assertRaises(fe.Rejected):
                extract(PROBE.replace(old,new,1))

    def test_swapped_same_type_binding(self):
        parse = fe.parse
        def forged(ast, *profile):
            target = next(n for n in fe.walk(ast) if n.get("kind") == "DeclRefExpr"
                          and fe.at(n) == PROBE.index("cl_free(p)") + len("cl_free("))
            other = next(n for n in fe.walk(ast) if n.get("kind") == "VarDecl" and n.get("name") == "q")
            target["referencedDecl"]["id"] = other["id"]
            return parse(ast,*profile)
        with patch.object(fe, "parse", forged), self.assertRaises(fe.Rejected):
            extract(PROBE)


class TrackingTests(unittest.TestCase):
    def test_denial_ordinal(self):
        runtime = Path(__file__).resolve().parents[1]/"runtime"/"tracking.c"
        harness = """
#include <assert.h>
#include <stddef.h>
extern void cl_reset(void), cl_fail_next(void), cl_fail_at(size_t);
extern size_t cl_attempts(void), cl_allocations(void), cl_live(void), cl_releases(void);
extern size_t *cl_alloc(size_t);
extern void cl_free(size_t *);
int main(void) {
    for (size_t j = 1; j <= 5; ++j) {
        cl_reset();
        size_t *old = cl_alloc(1);
        assert(old);
        cl_fail_at(j);
        for (size_t i = 1; i <= 6; ++i) {
            size_t *p = cl_alloc(1);
            assert((p == NULL) == (i == j));
            cl_free(p);
        }
        assert(cl_attempts() == 7 && cl_allocations() == 6);
        assert(cl_live() == 1 && cl_releases() == 5);
        cl_free(old);
    }
    cl_fail_at(2);
    cl_fail_next();
    assert(!cl_alloc(1));
    cl_fail_at(1);
    cl_reset();
    assert(!cl_attempts() && !cl_allocations() && !cl_releases() && !cl_live());
    size_t *p = cl_alloc(1);
    assert(p);
    cl_free(p);
}
"""
        with tempfile.TemporaryDirectory() as d:
            exe = Path(d)/"probe"
            subprocess.run(["gcc","-std=c17","-O3","-Wall","-Wextra","-Werror",runtime,
                            "-x","c","-","-o",exe],input=harness,text=True,check=True)
            subprocess.run([exe],cwd=d,check=True)
