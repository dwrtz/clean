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
    "missing_copy": ("cl_copy(q, t->values, t->cap);", "", True, True, "mapping"),
}


# Empty input stops immediately. The populated specimen has 64 ↦ 7 at
# slot zero, so inserting 128 ↦ 9 must traverse one collision and grow.
EMPTY = """def specimen : Args := ⟨Obj.empty, 128, 9⟩
theorem admissible : valid specimen := ⟨good_empty, by unfold allowed; decide⟩"""

POPULATED = """def specimen : Args :=
  ⟨⟨⟨1, 0, (Buf.zero 64).put 0 64, none, false⟩,
    ⟨1, 0, (Buf.zero 64).put 0 7, none, false⟩, 64, 0⟩, 128, 9⟩

theorem admissible : valid specimen := by
  have z := Buf.zero_ok (show 64 ≤ maxWord / 8 by decide)
  have keys := Buf.ok_put z 0 (show 64 ≤ maxWord by decide)
  have vals := Buf.ok_put z 0 (show 7 ≤ maxWord by decide)
  refine ⟨⟨⟨Heap.installed_ok 0 keys (by decide), Heap.installed_ok 0 vals (by decide),
    by decide⟩, rfl, rfl, rfl, ?_⟩, by unfold allowed; decide⟩
  intro j _ occupied
  by_cases h : j = 0
  · subst j
    exact ⟨rfl, fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  · simp [specimen, h] at occupied

theorem collision : NeedsGrowth specimen.p_t specimen.p_k := by
  intro j small same
  change j < 64 at small
  change j % 64 = 0 at same
  rw [Nat.mod_eq_of_lt small] at same
  subst j
  exact ⟨by decide, by decide⟩"""

FAULT = """change none = some (t,some r) at run
contradiction"""

PENDING = """have closed : CL.Meets (fun (u : State) (_ : Bool) => u.a.p_t.f_keys.tmp.isNone = true)
    (body (f+1) (init specimen decision)) := by
  rw [run]
  exact congrArg Option.isNone ok.1.1.1.1.2.1
change false = true at closed
contradiction"""

ROLLBACK = """have spec := ok.2
rw [post, if_neg (by decide), if_pos collision, if_neg (by decide), if_neg (by decide)] at spec
have same : CL.Meets (fun (u : State) (_ : Bool) => u.a.p_t.f_values.buf.data 0 = 7)
    (body (f+2) (init specimen decision)) := by
  rw [run]
  change t.a.p_t.f_values.buf.data 0 = 7
  rw [spec.2.1]
  rfl
change 0 = 7 at same
contradiction"""

MAPPING = """have spec := ok.2
rw [post, if_neg (by decide), if_pos collision, if_neg (by decide), if_pos (by decide)] at spec
have impossible : CL.Meets (fun (u : State) (_ : Bool) => ¬ Maps u.a.p_t 64 0)
    (body (f+2) (init specimen decision)) := by
  rw [run]
  change ¬ Maps t.a.p_t 64 0
  rw [spec.2.1]
  rintro (⟨bad, _⟩ | ⟨_, _, j, _, key, val⟩)
  · contradiction
  by_cases h : j = 0
  · simp [specimen, h] at val
  · simp [specimen, h] at key
change ¬ Maps _ 64 0 at impossible
exact impossible ⟨by decide, 0, by decide, rfl, rfl⟩"""


def witness(populated, why):
    # For all insufficient fuel amounts, the loop cannot have returned.
    # Once the final guard fits, execution reduces independently of extra fuel.
    proof = {"unclaimed allocation": PENDING, "rollback": ROLLBACK,
             "mapping": MAPPING}.get(why, FAULT)
    for _ in range(2 if populated else 1):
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
    if why == "rollback" and ret is False and state["t.values"][0] == 0:
        return "second allocation denied, existing value changed from 7 to 0"
    if why == "mapping" and ret is True and (state["t.keys"][0], state["t.values"][0]) == (64, 0):
        return "successful growth changed the mapping for 64 from 7 to 0"
    raise ValueError("missing counterexample")


def generate():
    clv.frozen()
    d = ROOT/"projects/table"
    original = (d/"unit.c").read_text()
    spec = (d/"Spec.lean").read_bytes()
    prefix, blocks, outputs, records = None, [], {}, {}
    for case, (old, new, populated, second, why) in TESTS.items():
        if original.count(old) != 1:
            raise ValueError("source context changed: "+old)
        raw = original.replace(old, new).encode()
        unit = frontend.extract(raw)
        ir.validate(unit)
        if clv.contract({"Spec.lean": spec}, unit) != (d/"contract.lock").read_bytes():
            raise ValueError("changed contract")
        args = {"t.keys": [64]+[0]*63 if populated else [],
                "t.values": [7]+[0]*63 if populated else [],
                "t.cap": 64 if populated else 0, "k": 128, "v": 9}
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
