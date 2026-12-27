import Lex
import Well

namespace CLean

-- Prefix traversal with explicit arities, parameter order and operator IDs.
-- Its spelling is independent of both printers, including the comparison bit.
def Op.code : Op → Nat
  | .bor => 124 | .bxor => 94 | .band => 38
  | .eq => 317 | .ne => 289 | .lt => 60 | .gt => 62
  | .le => 316 | .ge => 318 | .add => 43 | .sub => 45 | .mul => 42

def tree : Expr → String
  | .lit n => "lit " ++ toString n ++ "\n"
  | .arg n => "arg " ++ toString n ++ "\n"
  | .bin o l r => "op " ++ toString o.code ++ (if o.test then " 1\n" else " 0\n") ++
      tree l ++ tree r
  | .ite g a b => "op 63 0\n" ++ tree g ++ tree a ++ tree b

def traceUnit (fs : List Fn) : String :=
  String.join (fs.map fun f =>
    "fn " ++ f.name ++ " " ++ toString f.params.length ++ "\n" ++
    String.join (f.params.map fun p => "param " ++ p ++ "\n") ++ tree f.body)

/-- For each accepted compilation the entire input has a grammatical
    derivation, the serialized native tree agrees with it, and both targets
    evaluate to that tree's result on all 64-bit inputs. -/
structure Accepted (src tokens ast native defs : String) (fs : List Fn) : Prop where
  source : ∃ ts, Marked src ts tokens ∧ ParsedProgram ts fs
  coverage : tokens.length = src.length
  bytes : tokens.utf8ByteSize = src.utf8ByteSize
  tree_matches : ast = traceUnit fs
  c_correct : UnitSem .c fs native
  lean_correct : UnitSem .lean fs defs

def certify (src tokens ast native defs : String) :
    Except String { fs : List Fn // Accepted src tokens ast native defs fs } := do
  let some ⟨(ts, tags), chars⟩ := lexMarked src | throw "source spelling"
  match h : parseProgram ts with
  | none => throw "source grammar"
  | some fs =>
    if ht : ast = traceUnit fs then
      if hm : tokens = tags then
        if hc : native = emitC fs then
          if hl : defs = emitLean fs then
            have parsed := parseProgram_sound h
            have safe := parsed.unitOK
            have tagged : Marked src ts tokens := hm.symm ▸ chars
            return ⟨fs, ⟨⟨ts, tagged, parsed⟩, tagged.coverage, tagged.byteCoverage, ht,
              hc.symm ▸ emitC_correct fs safe, hl.symm ▸ emitLean_correct fs safe⟩⟩
          else throw "Lean generator"
        else throw "C generator"
      else throw "token trace"
    else throw "parser trace"

def validate (src tokens ast native defs : String) : Except String (List Fn) :=
  (certify src tokens ast native defs).map Subtype.val

theorem validate_sound {src tokens ast native defs fs}
    (h : validate src tokens ast native defs = .ok fs) : Accepted src tokens ast native defs fs := by
  unfold validate at h
  cases eq : certify src tokens ast native defs with
  | error _ => rw [eq] at h; contradiction
  | ok result =>
    rw [eq] at h
    have he : result.val = fs := Except.ok.inj h
    exact he ▸ result.property
end CLean
