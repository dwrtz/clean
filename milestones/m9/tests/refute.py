"""Exhibit valid inputs refuting the actual generated Claims of broken table variants.

Each witness is checked in Lean, independently of the submitted Proof.lean
and the accompanying interpreter diagnostic. No mutant runs natively.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from textwrap import indent
import argparse
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from core import frontend, ir, emit
import clv

DISCARD = "cl_free(p);"
CHECK = """if (q == 0) {
            cl_free(p);
            return false;
        }"""
# Original, replacement, populated input, permission for second allocation,
# expected interpreter failure (or semantic mismatch).
TESTS = {
    "abandoned_fresh": (DISCARD, "", False, False, "unclaimed allocation"),
    "double_discard": (DISCARD, DISCARD+" "+DISCARD, False, False, "dead pointer p"),
    "unchecked_second": (CHECK, "", True, False, "null pointer q"),
    "lost_owner": ("        cl_free(t->values);", "", True, True, "invalid ownership transfer"),
    "damaged_rollback": (DISCARD, DISCARD+" t->values[0] = 0;", True, False, "rollback"),
    "missing_value": ("q[h] = t->values[j];", "", True, True, "mapping"),
    "old_modulus": ("t->keys[j] % n", "t->keys[j] % t->cap", True, True, "modulus"),
    "missing_increment": ("t->used = t->used + 1;", "", True, True, "used"),
}


# The old layout comes from inserting 15 ↦ 7 and then keys 1..6 ↦ 0.
# Inserting 30 ↦ 9 probes through the original cluster, grows from 15 to
# 31, moves key 15 to slot 15 and places key 30 in slot 30.
EMPTY = """def specimen : Args := ⟨Obj.empty, 30, 9⟩
theorem admissible : valid specimen := ⟨good_empty, by unfold allowed; decide⟩"""

POPULATED = """def priorKeys : Buf := ⟨15, fun j => if j = 0 then 15 else if j < 7 then j else 0⟩

def specimen : Args :=
  ⟨⟨⟨1, 0, priorKeys, none, false⟩,
    ⟨1, 0, (Buf.zero 15).put 0 7, none, false⟩, 15, 7, 0⟩, 30, 9⟩

theorem admissible : valid specimen := by
  have keys : priorKeys.ok := by
    refine ⟨by decide, ?_⟩
    intro j _
    simp [priorKeys,maxWord]
    split <;> first | omega | (split <;> omega)
  have z := Buf.zero_ok (show 15 ≤ maxWord / 8 by decide)
  have vals := Buf.ok_put z 0 (show 7 ≤ maxWord by decide)
  refine ⟨⟨⟨Heap.installed_ok 0 keys (by decide), Heap.installed_ok 0 vals (by decide),
    by decide, by decide⟩, rfl, rfl, by decide, by decide, ?_⟩, by unfold allowed; decide⟩
  intro j lt occupied
  change j < 15 at lt
  refine ⟨0,by decide,?_,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  by_cases h : j = 0
  · subst j
    rfl
  have low : j < 7 := by
    apply Classical.byContradiction
    intro high
    simp [specimen,priorKeys,h,high] at occupied
  simp [specimen,priorKeys,h,low,slot,Nat.mod_eq_of_lt lt,lt]

theorem collision : NeedsGrowth specimen.p_t specimen.p_k := by
  refine ⟨?_,by decide⟩
  rintro v ⟨_,j,_,key,_⟩
  simp [specimen,priorKeys] at key
  split at key <;> first | omega | (split at key <;> omega)"""

FAULT = """change none = some (t,some r) at run
contradiction"""

PENDING = """have closed : CL.Meets (fun (u : State) (_ : Bool) => u.a.p_t.f_keys.tmp.isNone = true)
    (body f (init specimen decision)) := by
  rw [run]
  exact congrArg Option.isNone ok.1.1.1.1.2.1
change false = true at closed
contradiction"""

ROLLBACK = """have spec := ok.2
rw [post, if_neg (by decide), if_pos collision, if_neg (by decide), if_neg (by decide)] at spec
have same : CL.Meets (fun (u : State) (_ : Bool) => u.a.p_t.f_values.buf.data 0 = 7)
    (body (f+8) (init specimen decision)) := by
  rw [run]
  change t.a.p_t.f_values.buf.data 0 = 7
  rw [spec.2.1]
  rfl
change 0 = 7 at same
contradiction"""

SUCCESS = """have spec := ok.2
rw [post, if_neg (by decide), if_pos collision, if_neg (by decide), if_pos (by decide)] at spec
"""

MAPPING = SUCCESS + """have impossible : CL.Meets (fun (u : State) (_ : Bool) => ¬ Maps u.a.p_t 15 0)
    (body (f+16) (init specimen decision)) := by
  rw [run]
  change ¬ Maps t.a.p_t 15 0
  rw [spec.2.1]
  rintro (⟨bad, _⟩ | ⟨_, _, j, _, key, val⟩)
  · contradiction
  by_cases h : j = 0
  · simp [specimen, h] at val
  · simp [specimen, priorKeys, h] at key
    split at key <;> omega
change ¬ Maps _ 15 0 at impossible
exact impossible ⟨by decide, 15, by decide, rfl, rfl⟩"""

MODULUS = """have layout : CL.Meets (fun (u : State) (_ : Bool) =>
    u.a.p_t.f_keys.buf.size = 31 ∧ u.a.p_t.f_keys.buf.data 0 = 15 ∧ u.a.p_t.f_keys.buf.data 15 = 0)
    (body (f+16) (init specimen decision)) := ⟨rfl,rfl,rfl⟩
rw [run] at layout
change t.a.p_t.f_keys.buf.size = 31 ∧ t.a.p_t.f_keys.buf.data 0 = 15 ∧
  t.a.p_t.f_keys.buf.data 15 = 0 at layout
obtain ⟨size,key,empty⟩ := layout
obtain ⟨d,_,pos,prior⟩ := ok.1.2.2.2.2.2 0 (by omega) (by omega)
rw [size,key] at pos prior
cases d with
| zero => contradiction
| succ d => exact (prior 0 (Nat.zero_lt_succ d)).1 empty"""

USED = SUCCESS + """have num : CL.Meets (fun (u : State) (_ : Bool) => u.a.p_t.f_used = 8)
    (body (f+16) (init specimen decision)) := by
  rw [run]
  exact spec.2.2.2.1
change 7 = 8 at num
contradiction"""


def witness(populated, why):
    # The first sixteen natural numbers cover insufficient budgets in any
    # successful-growth witness. Larger budgets normalize with an arbitrary
    # residual f. On rollback only the initial search requires fuel.
    proof = {"unclaimed allocation": PENDING, "rollback": ROLLBACK,
             "mapping": MAPPING, "modulus": MODULUS, "used": USED}.get(why, FAULT)
    needed = 0 if not populated else (8 if why == "rollback" else 16)
    for _ in range(needed):
        proof = ("cases f with\n| zero =>\n" + indent(FAULT, "  ") +
                 "\n| succ f =>\n" + indent(proof, "  "))
    return indent(proof, "  ")


def diagnose(unit, args, permit, why):
    try:
        state, ret = ir.run(unit, "table_put", args, permit=permit)
    except ir.Fault as err:
        if str(err) != why:
            raise
        return str(err)
    keys, values = state["t.keys"], state["t.values"]
    if why == "rollback" and ret is False and values[0] == 0:
        return "second allocation denied, existing value changed from 7 to 0"
    if why == "mapping" and ret is True and (keys[15], values[15]) == (15, 0):
        return "successful growth changed the mapping for 15 from 7 to 0"
    if why == "modulus" and ret is True and len(keys) == 31 and keys[0] == 15 and keys[15] == 0:
        return "key 15 at index 0 is unreachable from its vacant home slot 15"
    if why == "used" and ret is True and state["t.used"] == 7:
        return "counter stayed at 7 after inserting an eighth key"
    raise ValueError("missing counterexample")


SETUP = [(15,7), *((k,0) for k in range(1,7))]


def fixtures(original):
    # Confirm the populated witness occurs in the unmodified program by
    # executing ordinary inserts. Lean also checks its validity independently.
    original_unit = frontend.extract(original.encode())
    empty = {"t.keys": [], "t.values": [], "t.cap": 0, "t.used": 0}
    populated = {"t.keys": [15,1,2,3,4,5,6]+[0]*8, "t.values": [7]+[0]*14,
                 "t.cap": 15, "t.used": 7}
    table = empty
    for k,v in SETUP:
        state, result = ir.run(original_unit, "table_put", dict(table,k=k,v=v))
        if result is not True or state["$issued"] != 2 or state["$released"] != 0:
            raise ValueError("unexpected allocation while preparing specimen")
        table = {name:state[name] for name in empty}
    if table != populated:
        raise ValueError("the original table no longer reaches the expected input")
    return empty, populated


def generate():
    clv.frozen()
    d = ROOT/"projects/table"
    original = (d/"unit.c").read_text()
    spec = (d/"Spec.lean").read_bytes()
    small, full = fixtures(original)
    prefix, blocks, outputs, records = None, [], {}, {}
    for case, (old, new, populated, second, why) in TESTS.items():
        if original.count(old) != 1:
            raise ValueError("source context changed: "+old)
        raw = original.replace(old, new).encode()
        unit = frontend.extract(raw)
        ir.validate(unit)
        if clv.contract({"Spec.lean": spec}, unit) != (d/"contract.lock").read_bytes():
            raise ValueError("changed contract")
        args = dict(full if populated else small, k=30, v=9)
        permit = (True, second)
        diagnostic = diagnose(unit, args, permit, why)
        before, sep, body = emit.generate(unit, spec.decode(), "", audit=False).partition("namespace Project\n")
        if not sep or prefix is not None and before != prefix:
            raise ValueError("unexpected generated prefix")
        prefix = before
        # Share only identical semantics. Every mutant has its own Claim.
        ns = "Case_"+case
        blocks.append(f"""namespace {ns}
{sep}{body}
namespace Project.F_table_put
{POPULATED if populated else EMPTY}

def decision : Permit := {"fun _ => true" if second else "fun i => decide (i = 0)"}

theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen decision admissible
{witness(populated, why)}

#print axioms refuted
end Project.F_table_put
end {ns}""")
        outputs[case+".c"] = raw
        records[case] = dict(project="table", function="table_put", permit=permit, inputs=args,
                             original_setup=SETUP if populated else [],
                             source=clv.sha(raw), diagnostic=diagnostic,
                             theorem=f"{ns}.Project.F_table_put.refuted")
    code = (prefix + "\n\n".join(blocks) + "\n").encode()
    outputs["Refutations.lean"] = code
    with TemporaryDirectory() as t:
        path = Path(t)
        (path/"Refutations.lean").write_bytes(code)
        log = clv.run([clv.LEAN, *clv.LEAN_FLAGS, "Refutations.lean"], path).decode().splitlines()
        if len(log) != len(records):
            raise ValueError(log)
        for r, line in zip(records.values(), log):
            if not line.startswith("'"+r["theorem"]+"' "):
                raise ValueError(line)
            suffix = line.split("' ", 1)[1]
            if suffix == "does not depend on any axioms":
                r["axioms"] = []
            elif suffix.startswith("depends on axioms: [") and suffix.endswith("]"):
                r["axioms"] = suffix.split("[", 1)[1][:-1].split(", ")
                if set(r["axioms"])-clv.ALLOWED:
                    raise ValueError(line)
            else:
                raise ValueError(line)
    outputs["cases.json"] = clv.encode(records)
    return outputs


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    files = generate()
    if args.write is not None:
        args.write.mkdir(exist_ok=False)
        for name, content in files.items():
            (args.write/name).write_bytes(content)
    elif files != {p.name:p.read_bytes() for p in (ROOT/"evidence/refutations").iterdir()}:
        raise ValueError("refutation evidence differs")
    print(len(TESTS), "negated claims checked by Lean")
