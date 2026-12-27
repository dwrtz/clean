"""Compile validated IR to typed applications of the Lean command semantics."""
from pathlib import Path
import re
from . import ir

TYPES = dict(u64="Nat", bool="Bool", ro="CL.Buf", rw="CL.Buf", owner="CL.Heap", record="Obj")
OPS = dict(zip("+ - * / % < <= > >= == != && || !".split(),
               "add sub mul udiv umod lt le gt ge eq ne both either neg".split()))

HELPERS = """
namespace CL

def Buf.ok (b : Buf) : Prop :=
  b.size ≤ maxWord / 8 ∧ ∀ i, i < b.size → b.data i ≤ maxWord

theorem Buf.ok_put {b : Buf} (h : b.ok) (i : Nat) {x : Nat} (hx : x ≤ maxWord) :
    (b.put i x).ok := ⟨h.1, Buf.put_preserves b i x h.2 hx⟩

def Meets {S R : Type} (post : S → R → Prop) : Option (S × Option R) → Prop
  | some (s, some r) => post s r
  | _ => False

theorem total0 {S R : Type} {c : Cmd S R} {s : S} {post : S → R → Prop}
    (h : Meets post (c 0 s)) : Total c s post := by
  generalize e : c 0 s = result at h
  rcases result with _ | ⟨t, _ | r⟩
  · exact False.elim h
  · exact False.elim h
  · exact ⟨0, t, r, e, h⟩

end CL
open CL
namespace Project
"""

# These are hygiene checks. Project Lean files are trusted executable inputs.
BLOCKED = re.compile(r"#|\b(?:sorry|admit|axiom|unsafe|opaque|partial|noncomputable|"
                     r"native_decide|run_tac|run_elab|set_option|import|prelude|"
                     r"macro|syntax|elab|notation|initialize|builtin_initialize|"
                     r"implemented_by|extern|csimp|meta|unseal)\b")


def client(src):
    match = BLOCKED.search(src)
    if match:
        raise ValueError(f"unsupported Lean directive or token {match.group()}")
    return src


def struct(name, decls, prefix):
    fields = ''.join(f"\n  {prefix}{d['name']} : {TYPES[d['type']]}" for d in decls)
    return f"structure {name} where{fields}\n"


def arg(name):
    return "p_" + name.replace(".", ".f_")


def signature(unit, fn):
    tests = []
    for name, ty in ir.slots(unit, fn).items():
        if name not in fn['locals']:
            tests.append("a." + arg(name) + (" ≤ maxWord" if ty == 'u64' else ".ok"))
    ns = "F_" + fn['name']
    a = "a" if tests else "_a"
    return (f"namespace {ns}\n" + struct("Args", fn["params"], "p_") +
            f"def valid ({a} : Args) : Prop := " + (" ∧ ".join(tests) or "True") +
            f"\nend {ns}\n")


class Lower:
    def __init__(self, fn):
        self.fn = fn
        self.ty = TYPES[fn["ret"]]
        self.decls = []
        self.nloop = 0

    def path(self, name):
        return "v_" + name if name in self.fn["locals"] else "a." + arg(name)

    def getter(self, name):
        return f"(fun s : State => s.{self.path(name)})"

    def setter(self, name):
        path = self.path(name).split(".")
        value = "x"
        while path:
            field = path.pop()
            base = ".".join(["s", *path])
            value = "{" + base + " with " + field + " := " + value + "}"
        return f"(fun (s : State) x => {value})"

    def expr(self, e):
        op = e['op']
        if op == 'lit':
            return f"(CL.lit ({str(e['value']).lower()} : {TYPES[e['type']]}))"
        if op == 'get':
            return f"(CL.get {self.getter(e['name'])})"
        if op == 'load':
            return f"(CL.load {self.getter(e['name'])} {self.expr(e['index'])})"
        b = "" if op == "!" else " " + self.expr(e['b'])
        return f"(CL.{OPS[op]} {self.expr(e['a'])}{b})"

    def stmt(self, s):
        op = s['op']
        if op == "set":
            return f"(CL.assign {self.setter(s['name'])} {self.expr(s['value'])})"
        if op == "store":
            return (f"(CL.store {self.getter(s['name'])} {self.setter(s['name'])} "
                    f"{self.expr(s['index'])} {self.expr(s['value'])})")
        if op == "return":
            return f"(CL.ret {self.expr(s['value'])})"
        if op == "if":
            return f"(CL.branch {self.expr(s['cond'])} {self.block(s['yes'])} {self.block(s['no'])})"
        assert op == "while"
        self.nloop += 1
        i = self.nloop
        step = self.block(s['body'])
        self.decls.extend([f"def cond{i} : CL.Expr State Bool := {self.expr(s['cond'])}",
                           f"def step{i} : CL.Cmd State {self.ty} := {step}"])
        return f"(CL.loop cond{i} step{i})"

    def block(self, stmts):
        code = [self.stmt(s) for s in stmts]
        result = code.pop() if code else "CL.skip"
        for c in reversed(code):
            result = f"(CL.seq {c}\n    {result})"
        return result

    def program(self):
        ns = "F_" + self.fn['name']
        loc = self.fn['locals']
        body = self.block(self.fn['body'])
        return "\n".join([f"namespace {ns}", "structure State where", "  a : Args",
                          *(f"  v_{k} : Nat" for k in loc),
                          f"def init (a : Args) : State := ⟨a{', 0'*len(loc)}⟩",
                          *self.decls, f"def body : CL.Cmd State {self.ty} :=\n  {body}",
                          "def Claim : Prop := ∀ s : Args, valid s → pre s →",
                          "  CL.Total body (init s) (fun t r => post s t.a r)",
                          f"end {ns}\n"])


def automatic(unit, repair):
    rules = "body init pre post valid seq ret branch skip assign store load get lit"
    # Qualify all semantic operators, including those that conflict with Lean names.
    rules = rules.split()
    simp = ", ".join(rules[:5] + ["CL." + r for r in rules[5:] + list(OPS.values())])
    suffix = "\n  all_goals simp [CL.Meets, post]"
    if repair:
        suffix = """
  all_goals repeat' (split <;> try simp_all)
  all_goals simp [CL.Meets, post] <;> omega"""
    return "\n".join(f"""namespace F_{f['name']}
theorem proved : Claim := by
  intro s hv hp
  apply CL.total0
  simp_all [{simp}]{suffix}
end F_{f['name']}
""" for f in unit['functions'])


def generate(unit, spec, proof, audit=True):
    if unit["schema"] >= 2:
        from . import owned
        return owned.generate(unit, spec, proof, audit)
    ir.validate(unit)
    code = [Path(__file__).with_name('Semantics.lean').read_text(), HELPERS]
    if unit["record"]:
        code.append(struct("Obj", unit["record"]["fields"], "f_"))
    code.extend(signature(unit, f) for f in unit['functions'])
    code.append(client(spec))
    code.extend(Lower(f).program() for f in unit['functions'])
    code.append(client(proof))
    if audit:
        for f in unit['functions']:
            n = f["name"]
            code.append(f"""theorem checked_{n} : F_{n}.Claim := F_{n}.proved
theorem possible_{n} : ∃ a : F_{n}.Args, F_{n}.valid a ∧ F_{n}.pre a := F_{n}.witness
#print axioms checked_{n}
#print axioms possible_{n}""")
    return "\n".join([*code, "end Project", ""])
