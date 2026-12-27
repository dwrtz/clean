"""Schema 2 translation. Reuse schema 1 expressions, control flow and typed states."""
from pathlib import Path
from . import ir
from .emit import TYPES, Lower, HELPERS, struct, client


def record(f):
    return next(p["name"] for p in f["params"] if p["type"] == "record")


def owner(unit):
    return next(p["name"] for p in unit["record"]["fields"] if p["type"] == "owner")


def destructor(unit):
    ds = [f for f in unit["functions"] if f["contract"].endswith(".destroy")]
    if len(ds) != 1 or len(ds[0]["params"]) != 1 or any(p['type']=='fresh' for p in ds[0]['ptrs']):
        raise ValueError("expected one .destroy contract with only a record parameter and no allocation")
    return ds[0]


def signature(f):
    lines = []
    defaults = []
    for p in f['params']:
        nm = 'a.p_' + p['name']
        if p['type'] == 'record':
            defaults.append('Obj.empty')
        elif p['type'] == 'u64':
            lines.append(nm + ' ≤ maxWord')
            defaults.append('0')
        else:
            lines.append(f'({nm}.ok ∧ 0 < {nm}.size)')
            defaults.append('Buf.zero 1')
    ns = 'F_' + f['name']
    bind = "a" if lines else "_a"
    cond = " ∧ ".join(lines) or "True"
    return (f"namespace {ns}\n" + struct('Args', f['params'], 'p_') +
            f"def allowed ({bind} : Args) : Prop := {cond}\n" +
            f"def sample : Args := ⟨{', '.join(defaults)}⟩\nend {ns}\n")


class OwnedLower(Lower):
    def __init__(self, unit, fn):
        super().__init__(fn)
        self.env = ir.slots(unit, fn)
        self.own = record(fn) + "." + owner(unit)
        self.h = 's.' + self.path(self.own)

    def expr(self, e):
        op, name = e["op"], e.get("name")
        if op in ("null", "nonnull"):
            test = 'isNone' if op == 'null' else 'isSome'
            return f"(fun (s : State) => if s.v_{name} then none else some {self.h}.tmp.{test})"
        if op == 'load' and self.env[name] in ('alias','owner','fresh'):
            idx = self.expr(e['index'])
            fn = {'owner':'load', 'fresh':'freshLoad', 'alias':f'read s.v_{name}'}[self.env[name]]
            guard = f"if s.v_{name} then none else " if self.env[name]=='fresh' else ""
            return f"(fun (s : State) => {guard}({idx} s).bind (fun i => {self.h}.{fn} i))"
        return super().expr(e)

    def stmt(self, st):
        op, name, h = st['op'], st.get('name'), self.h
        guard, moved = "", ""
        if op=='borrow':
            return (f"(fun _ (s : State) => {h}.borrow.bind "
                    f"(fun id => some ({{s with v_{name} := id}}, none)))")
        if op in ('free', 'clear'):
            change = f"{h}.{op}"
        elif op=='move':
            src = st['src']
            change = f"{h}.install"
            guard = f"if s.v_{src} then none else "
            moved = f"v_{src} := true, "
        elif op in ('copy', 'alloc'):
            size = self.expr(st['size'])
            fn = "alloc s.permit" if op=="alloc" else "copy"
            if op == "copy":
                guard = f"if s.v_{name} then none else "
            change = f"({size} s).bind (fun n => {h}.{fn} n)"
        elif op=='store' and self.env[name] in ('owner','fresh'):
            idx, val = self.expr(st['index']), self.expr(st['value'])
            fn = 'store'
            if self.env[name]=='fresh':
                guard, fn = f"if s.v_{name} then none else ", "freshStore"
            change = f"({idx} s).bind (fun i => ({val} s).bind (fun x => {h}.{fn} i x))"
        else:
            return super().stmt(st)
        obj, field = self.own.split('.')
        result = ("{s with " + moved + "a := {s.a with p_" + obj +
                  " := {s.a.p_" + obj + " with f_" + field + " := k}}}")
        return (f"(fun _ (s : State) => {guard}({change}).bind "
                f"(fun k => some ({result}, none)))")

    def program(self):
        f = self.fn
        ns, obj = "F_" + f['name'], "p_" + record(f)
        variables = [(k,'Nat','0') for k in f['locals']]
        for d in f["ptrs"]:
            variables.append((d['name'],'Bool','false') if d['type']=='fresh' else (d['name'],'Nat','0'))
        body = self.block(f["body"])
        init = ', '.join(['a','permit',*(v for _,_,v in variables)])
        extra = f" ∧ Drained t.a.{obj}" if f['contract'].endswith('.destroy') else ""
        return "\n".join([f"namespace {ns}",
            f"def valid (a : Args) : Prop := Good a.{obj} ∧ allowed a",
            "theorem witness : ∃ a : Args, valid a := by",
            "  refine ⟨sample, good_empty, ?_⟩",
            "  simp [allowed, sample, CL.Buf.ok, CL.maxWord]",
            "structure State where", "  a : Args", "  permit : Bool",
            *(f"  v_{k} : {ty}" for k,ty,_ in variables),
            f"def init (a : Args) (permit : Bool) : State := ⟨{init}⟩",
            *self.decls, f"def body : CL.Cmd State {self.ty} :=\n  {body}",
            "def Claim : Prop := ∀ (a : Args) (permit : Bool), valid a →",
            "  CL.Total body (init a permit) (fun t r =>",
            f"    Good t.a.{obj} ∧ post a t.a permit r{extra})",
            f"end {ns}\n"])


def history(unit):
    """Instantiate an execution relation using the actual generated bodies."""
    dst = destructor(unit)
    requests, actions, cases = [], [], []
    for f in unit['functions']:
        n = f['name']
        ns, obj = 'F_'+n, 'p_'+record(f)
        args = f"(a : {ns}.Args) (p : Bool) (h : {ns}.allowed a)"
        start = "{a with " + obj + " := s}"
        requests.append(f"  | q_{n} {args}")
        actions.append(f"""  | do_{n} (s : Obj) {args} (fuel : Nat) (t : {ns}.State) (r : {TYPES[f['ret']]})
      (run : {ns}.body fuel ({ns}.init {start} p) = some (t, some r))
      (spec : {ns}.post {start} t.a p r) :
      Executes s (.q_{n} a p h) t.a.{obj}""")
        proof = 'spec, _' if f==dst else 'spec'
        cases.append(f"""  | q_{n} a p h =>
    obtain ⟨f, t, r, run, ok, {proof}⟩ := checked_{n} {start} p ⟨hs, h⟩
    exact ⟨_, .do_{n} s a p h f t r run spec, ok⟩""")
    d, obj = 'F_'+dst['name'], 'p_'+record(dst)
    return "\n".join(["inductive Request where", *requests,
        "inductive Executes : Obj → Request → Obj → Prop where", *actions,
        """theorem execute (s : Obj) (hs : Good s) (q : Request) :
    ∃ t, Executes s q t ∧ Good t := by
  cases q with""", *cases,
        """inductive Trace : Obj → List Request → Obj → Prop where
  | nil (s : Obj) : Trace s [] s
  | cons {s t u : Obj} {q : Request} {qs : List Request}
      (step : Executes s q t) (safe : Good t) (tail : Trace t qs u) :
      Trace s (q :: qs) u

theorem run_trace (qs : List Request) (s : Obj) (hs : Good s) :
    ∃ t, Trace s qs t ∧ Good t := by
  induction qs generalizing s with
  | nil => exact ⟨_, .nil s, hs⟩
  | cons q qs ih =>
    obtain ⟨t, step, ok⟩ := execute s hs q
    obtain ⟨u, steps, final⟩ := ih t ok
    exact ⟨u, .cons step ok steps, final⟩""",
        f"""theorem lifetime (qs : List Request) :
    ∃ t fuel u r, Trace Obj.empty qs t ∧ Good t ∧
      {d}.body fuel ({d}.init ⟨t⟩ true) = some (u, some r) ∧
      Good u.a.{obj} ∧ {d}.post ⟨t⟩ u.a true r ∧ Drained u.a.{obj} := by
  obtain ⟨t, trace, ok⟩ := run_trace qs Obj.empty good_empty
  obtain ⟨fuel, u, r, run, h⟩ := checked_{dst['name']} ⟨t⟩ true ⟨ok, trivial⟩
  exact ⟨t, fuel, u, r, trace, ok, run, h⟩
#print axioms lifetime"""])


def generate(unit, spec, proof, audit=True):
    ir.validate(unit)
    destructor(unit)
    root = Path(__file__).parent
    fields = unit['record']['fields']
    values = ["(⟨0, 0, Buf.zero 0, none, false⟩ : Heap)" if d['type']=='owner' else '0' for d in fields]
    valid = [f"o.f_{d['name']}" + ('.ok' if d['type']=='owner' else ' ≤ maxWord') for d in fields]
    h = 'o.f_' + owner(unit)
    code = [(root/'Semantics.lean').read_text(), HELPERS.split("open CL")[0],
            (root/'Heap.lean').read_text(), 'open CL\nnamespace Project',
            struct('Obj',fields,'f_'), f"def Obj.empty : Obj := ⟨{', '.join(values)}⟩",
            f"def Obj.valid (o : Obj) : Prop := {' ∧ '.join(valid)}",
            f"def Drained (o : Obj) : Prop := {h}.buf.size = 0 ∧ {h}.issued = {h}.released"]
    code.extend(signature(f) for f in unit['functions'])
    code += [client(spec), """def Good (o : Obj) : Prop := o.valid ∧ invariant o
theorem good_empty : Good Obj.empty := by
  refine ⟨?_, initial⟩
  simp [Obj.empty, Obj.valid, Heap.ok, Heap.closed, Buf.ok, maxWord]"""]
    code.extend(OwnedLower(unit,f).program() for f in unit['functions'])
    code.append(client(proof))
    if audit:
        for f in unit['functions']:
            n = f['name']
            code.append(f"""theorem checked_{n} : F_{n}.Claim := F_{n}.proved
theorem possible_{n} : ∃ a : F_{n}.Args, F_{n}.valid a := F_{n}.witness
#print axioms checked_{n}
#print axioms possible_{n}""")
        code.append(history(unit))
    return "\n".join([*code, "end Project", ""])
