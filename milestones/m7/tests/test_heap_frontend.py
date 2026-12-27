"""Generic C17 probes for the exact schema 2 ownership syntax."""
import unittest
from unittest.mock import patch

from core import frontend as fe, ir


HEAD = "#include <stddef.h>\n#include <stdbool.h>\n"
EXTERNS = """extern size_t *cl_alloc(size_t);
extern void cl_free(size_t *);
extern void cl_copy(size_t *, const size_t *, size_t);
"""
RECORD = "typedef struct { size_t k; size_t *words; } R;\n"
PROBE = HEAD + EXTERNS + RECORD + """
/*@ contract Probe.change; @*/
bool change(R *r, size_t n, const size_t *input, size_t *output) {
    size_t count = r->k;
    size_t *p = cl_alloc(n + 1);
    if (p == 0)
        return false;
    size_t *a = r->words;
    cl_copy(p, r->words, count);
    if (count != 0) {
        p[0] = a[0];
        output[0] = p[0];
    }
    if (p != 0)
        p[n] = input[0];
    cl_free(r->words);
    r->words = p;
    return true;
}

/*@ contract Probe.reset; @*/
size_t reset(R *r) {
    cl_free(r->words);
    r->words = 0;
    return r->k;
}
"""


class HeapFrontendTests(unittest.TestCase):
    def read(self, text):
        unit = fe.extract(text.encode())
        ir.validate(unit)
        return unit

    def reject_edits(self, edits):
        for old, new in edits:
            with self.subTest(old=old, new=new):
                self.assertIn(old, PROBE)
                with self.assertRaises(fe.Rejected) as e:
                    fe.extract(PROBE.replace(old, new, 1).encode())
                self.assertIsInstance(e.exception.at, int)

    def test_profile_boundary(self):
        plain = HEAD + RECORD + """/*@ contract Probe.read; @*/
size_t read_word(R *r) { return r->words[0]; }
"""
        unit = self.read(plain)
        self.assertEqual(unit["schema"], 1)
        self.assertEqual(unit["record"]["fields"][1]["type"], "rw")
        self.assertNotIn("ptrs", unit["functions"][0])
        with self.assertRaises(fe.Rejected):
            fe.extract(plain.replace("return r->words[0];", "size_t *a = r->words; return a[0];").encode())

    def test_typed_operations(self):
        unit = self.read(PROBE)
        self.assertEqual(unit["schema"], 2)
        self.assertEqual(unit["record"]["fields"], [{"name":"k", "type":"u64"},
                                                    {"name":"words", "type":"owner"}])
        fn, reset = unit["functions"]
        self.assertEqual(fn["locals"], ["count"])
        self.assertEqual(fn["ptrs"], [{"name":"p", "type":"fresh"}, {"name":"a", "type":"alias"}])
        self.assertEqual(reset["ptrs"], [])
        body = fn["body"]
        self.assertEqual([s["op"] for s in body],
                         ["set", "alloc", "if", "borrow", "copy", "if", "if", "free", "move", "return"])
        self.assertEqual(body[1]["size"]["op"], "+")
        self.assertEqual(body[2]["cond"], dict(op="null", type="bool", name="p", at=PROBE.index("p == 0")))
        self.assertEqual(body[3], dict(op="borrow", name="a", src="r.words", at=PROBE.index("size_t *a")))
        self.assertEqual(body[4]["name"], "p")
        self.assertEqual(body[4]["src"], "r.words")
        self.assertEqual(body[4]["size"]["name"], "count")
        self.assertEqual(body[5]["yes"][0]["value"]["name"], "a")
        self.assertEqual(body[5]["yes"][1]["value"]["name"], "p")
        self.assertEqual(body[6]["cond"]["op"], "nonnull")
        self.assertEqual(body[6]["yes"][0]["value"]["name"], "input")
        self.assertEqual(body[7], dict(op="free", name="r.words", at=PROBE.index("cl_free(r")))
        self.assertEqual(body[8], dict(op="move", name="r.words", src="p", at=PROBE.index("r->words = p")))
        self.assertEqual(reset["body"][1], dict(op="clear", name="r.words", at=PROBE.index("r->words = 0")))

    def test_names_and_nested_scope(self):
        unit = self.read(PROBE.replace("words","block").replace("size_t *a = r->block;",
                         "if (n > 0) { size_t *tmp = r->block; r->block[0] = tmp[0]; }\n"
                         "    size_t *a = r->block;").replace("\n","\r\n"))
        fn = unit["functions"][0]
        self.assertEqual([p["name"] for p in fn["ptrs"]], ["p","tmp","a"])
        self.assertEqual(fn["body"][3]["yes"][1]["name"], "r.block")

    def test_extern_and_record_requirements(self):
        self.reject_edits([
            (EXTERNS, ""), ("extern size_t *cl_alloc", "extern void *cl_alloc"),
            ("extern void cl_free(size_t *);\n", ""), ("const size_t *, size_t);", "size_t *, size_t);"),
            ("cl_alloc(size_t);", "cl_alloc(size_t n);"), ("cl_free(size_t *);", "cl_free(size_t *);\n#define X 1"),
            ("extern void cl_copy", "extern void other(size_t);\nextern void cl_copy"),
            (RECORD, ""), ("size_t k;", "size_t *other; size_t k;"),
            ("size_t k;", "const size_t *other; size_t k;"),
            ("reset(R *r)", "reset(R *r, R *q)"),
            ("R *r, size_t n", "R *r, size_t cl_alloc, size_t n"),
        ])
        for record, args in [("size_t x;", "R *r"), ("const size_t *p;", "R *r"),
                             ("size_t *p;", "size_t n")]:
            src = HEAD + EXTERNS + "typedef struct {" + record + "} R;\n"
            src += "/*@ contract Probe.f; @*/\nbool f(" + args + ") { return true; }\n"
            with self.subTest(record=record, args=args), self.assertRaises(fe.Rejected):
                fe.extract(src.encode())

    def test_pointer_roles_and_calls(self):
        self.reject_edits([
            ("cl_alloc(n + 1)", "cl_alloc(n++)"), ("cl_alloc(n + 1)", "output"),
            ("cl_copy(p, r->words, count)", "cl_alloc(count)"),
            ("cl_copy(p, r->words, count)", "cl_copy(output, r->words, count)"),
            ("cl_copy(p, r->words, count)", "cl_copy(p, a, count)"),
            ("cl_copy(p, r->words, count)", "cl_copy(p, input, count)"),
            ("cl_copy(p, r->words, count)", "cl_copy(p, r->words + 1, count)"),
            ("cl_free(r->words)", "cl_free(p)"), ("cl_free(r->words)", "cl_free(a)"),
            ("cl_free(r->words)", "cl_free(output)"), ("cl_free(r->words)", "cl_free(0)"),
            ("size_t *a = r->words;", "size_t *a = p;"), ("size_t *p =", "static size_t *p ="),
            ("p[0] = a[0]", "a[0] = p[0]"), ("p[n] = input[0]", "p = 0"),
            ("r->words = p;", "r->words = a;"), ("r->words = p;", "r->words = output;"),
            ("r->words = p;", "r->words = cl_alloc(n);"), ("r->words = 0", "r->words = NULL"),
            ("p == 0", "p == output"), ("p == 0", "p == NULL"), ("p == 0", "p == false"),
            ("p == 0", "!p"), ("p == 0", "r->words == 0"), ("p != 0", "a != 0"),
        ])

    def test_decl_identity(self):
        # A changed reference ID must fail even when spelling and types agree.
        parse = fe.parse
        def substitute(ast, *profile):
            ref = next(n for n in fe.walk(ast) if n.get("kind") == "DeclRefExpr"
                       and n["referencedDecl"]["name"] == "cl_copy")
            ref["referencedDecl"]["id"] = "0xdeadbeef"
            return parse(ast, *profile)
        with patch.object(fe, "parse", substitute), self.assertRaises(fe.Rejected):
            fe.extract(PROBE.encode())
