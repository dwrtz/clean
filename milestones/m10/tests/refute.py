"""Counterexamples to the actual generated worker Claims, independent of Proof.lean.

The three-element slice is a valid whole caller job and a valid subtask.
The examples exercise equality, clipping and pass-through in that order.
They are interpreted, never linked or executed natively.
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

ARGS = {"src": [4, 7, 2], "dst": [9, 9, 9], "n": 3, "ceiling": 4}
EXPECTED = ([4, 4, 2], 1)
# The last two fields designate a property and its expected bad observation.
TESTS = {
    "count_equal": ("src[i] > ceiling", "src[i] >= ceiling", "count", 2),
    "lost_increment": ("count = count + 1;", "count = count + 0;", "count", 0),
    "wrong_return": ("return count;", "return i;", "count", 3),
    "missing_clip": ("dst[i] = ceiling;", "dst[i] = src[i];", 1, 7),
    "missed_last": ("i < n", "i + 1 < n", 2, 9),
    "neighbor_store": ("dst[i] = src[i];", "dst[i+1] = src[i];", "fault", "out of bounds dst[3]"),
    "neighbor_read": ("src[i] > ceiling", "src[i+1] > ceiling", "fault", "out of bounds src[3]"),
    "no_progress": ("i = i + 1;", "i = i + 0;", "loop", "out of fuel"),
}

SPECIMEN = """def specimen : Args :=
  ⟨⟨3,fun j => if j = 0 then 4 else if j = 1 then 7 else 2⟩, ⟨3,fun _ => 9⟩, 3, 4⟩

theorem admissible : valid specimen ∧ pre specimen := by
  simp [valid,pre,specimen,Buf.ok,maxWord]
  intro j _
  split <;> (try split) <;> decide
"""

STALL = """-- The interpreter has a finite fuel cap. This proof covers every natural budget.
theorem stuck (f : Nat) (s : State) (i : s.v_i = 0) (n : s.a.p_n = 3)
    (src : s.a.p_src = specimen.p_src) (dst : s.a.p_dst.size = 3)
    (c : s.a.p_ceiling = 4) : CL.loop cond1 step1 f s = none := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    let t : State := {s with a := {s.a with p_dst := s.a.p_dst.put 0 4}}
    have test : cond1 s = some true := by simp [cond1,CL.lt,CL.get,i,n]
    have step : step1 f s = some (t,none) := by
      simp [step1,CL.seq,CL.branch,CL.store,CL.gt,CL.assign,CL.load,CL.get,CL.lit,CL.add,
        src,specimen,dst,c,i,t]
    rw [CL.loop,test]
    simpa [step] using ih t i n src dst c
"""

def witness(kind, wrong):
    if kind == "loop":
        return """  have fail : body f (init specimen) = none := by
    unfold body
    rw [CL.seq_continue (t := init specimen), CL.seq_continue (t := init specimen)]
    · exact CL.seq_fail (stuck f (init specimen) rfl rfl rfl rfl rfl)
    · rfl
    · rfl
  rw [fail] at run
  contradiction"""
    if kind == "fault":
        check = "True"
        good = "trivial"
        end = "exact bad"
    elif kind == "count":
        check = "y = hits specimen.p_src.data specimen.p_ceiling 3"
        good = "ok.1"
        end = f"change {wrong} = 1 at bad\ncontradiction"
    else:
        check = (f"u.a.p_dst.data {kind} = min (specimen.p_src.data {kind}) "
                 "specimen.p_ceiling")
        good = f"ok.2.2.2 {kind} (by decide)"
        end = f"change {wrong} = {EXPECTED[0][kind]} at bad\ncontradiction"
    left, right = ("u" if isinstance(kind, int) else "_", "y" if kind=="count" else "_")
    header = f"""  have bad : CL.Meets (fun ({left} : State) ({right} : Nat) => {check})
      (body f (init specimen)) := by
    rw [run]
    exact {good}
"""
    # Four units suffice for three iterations and a false guard. The last
    # branch has symbolic residual fuel so there is no bounded-proof loophole.
    for _ in range(3 if kind==2 else 4):
        end = "cases f with\n| zero => exact bad\n| succ f =>\n"+indent(end, "  ")
    return header + indent(end, "  ")


def diagnostic(unit, kind, wrong):
    try:
        result, r = ir.run(unit, "clip_chunk", ARGS, fuel=32)
    except ir.Fault as exc:
        if kind not in ("loop","fault") or not str(exc).startswith(wrong+" at "):
            raise
        return str(exc)
    if kind=="count" and r==wrong and r!=EXPECTED[1]:
        return f"expected count 1, returned {r}"
    if isinstance(kind,int) and result["dst"][kind]==wrong and wrong!=EXPECTED[0][kind]:
        return f"expected dst[{kind}] = {EXPECTED[0][kind]}, got {wrong}"
    raise ValueError("counterexample did not reproduce")


def generate():
    clv.frozen()
    d = ROOT/"projects/clip"
    files, baseline = clv.read_project(d)
    lock = (d/"contract.lock").read_bytes()
    if clv.contract(files,baseline) != lock:
        raise ValueError("worker lock changed")
    state, r = ir.run(baseline, "clip_chunk", ARGS)
    if (state["dst"],r)!=EXPECTED:
        raise ValueError("correct implementation failed the reference case")
    original = files["unit.c"].decode()
    spec = files["Spec.lean"].decode()
    common, blocks, outputs, records = None, [], {}, {}
    for case, (old, new, kind, wrong) in TESTS.items():
        if original.count(old)!=1:
            raise ValueError("source context changed: "+old)
        raw = original.replace(old,new).encode()
        unit = frontend.extract(raw)
        ir.validate(unit)
        if clv.contract(dict(files,**{"unit.c":raw}),unit) != lock:
            raise ValueError("mutation changed the locked specification")
        detail = diagnostic(unit,kind,wrong)
        before, sep, section = emit.generate(unit,spec,"",audit=False).partition("namespace Project\n")
        if not sep or common is not None and before!=common:
            raise ValueError("unexpected generated prefix")
        common = before
        ns = "Case_"+case
        blocks.append(f"""namespace {ns}
{sep}{section}
namespace Project.F_clip_chunk
{SPECIMEN}
{STALL if kind=="loop" else ""}
theorem refuted : ¬ Claim := by
  intro claim
  obtain ⟨f,t,r,run,ok⟩ := claim specimen admissible.1 admissible.2
{witness(kind,wrong)}

#print axioms refuted
end Project.F_clip_chunk
end {ns}""")
        outputs[case+".c"] = raw
        records[case] = dict(project="clip", function="clip_chunk", inputs=ARGS,
                             correct_output=EXPECTED[0], correct_count=EXPECTED[1],
                             source=clv.sha(raw), diagnostic=detail,
                             theorem=f"{ns}.Project.F_clip_chunk.refuted")
    code = (common + "\n\n".join(blocks) + "\n").encode()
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
