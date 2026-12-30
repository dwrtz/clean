import Meaning
import Emit
namespace CLean.Numeric
open CLean.Grid

theorem scalarText (s : Spec) : C.original s = C.render s (base s) := by
  simp [C.original,C.render,C.columns,base,Spec.outputs,C.nest,List.foldr_append]

theorem coverage (s : Spec) (q : Plan) (d : Point) (good : s.valid) (ok : legal s q) :
    let cells := (visits s q d).map (fun p => dense d p s.outputs)
    cells.Nodup ∧ (∀ i, i ∈ cells ↔ i < volume d s.outputs) := by
  have h := disjointWrites s q d good ok
  exact ⟨h.nodup_iff.mpr List.nodup_range,fun _ => h.mem_iff.trans List.mem_range⟩

/-- Group g operates on a distinct collection of lanes. -/
theorem registerSlot (w size g lane : Nat)
    (group : g < w/size) (offset : lane < size) :
    g*size + lane < w := by
  have h := Nat.mul_le_mul_right size group
  have h' := Nat.div_mul_le_self w size
  rw [Nat.succ_mul] at h
  omega

theorem pieces {α β : Type} (xs : List α) (w : Nat) (op : β → α → β) (acc : β) :
    (bands w xs).foldl (fun a ys => ys.foldl op a) acc = xs.foldl op acc := by
  rw [bands]
  split
  · simp
  · rw [List.foldl_cons,pieces (xs.drop w),← List.foldl_append,List.take_append_drop]
termination_by xs.length
decreasing_by simp_all; omega

def Correct (s : Spec) (q : Plan) :=
  legal s q ∧ ∀ d strides, Fits s d strides →
    ((visits s q d).map (fun z => dense d z s.outputs)).Perm
      (List.range (volume d s.outputs)) ∧
    ∀ p ∈ visits s q d,
      (∀ u ∈ loads s q d strides p, reads s d strides u) ∧
      (∀ a b xs ys, loads s q d strides p = xs ++ ys →
        total xs (contribution s.mode a b) < 2^32) ∧
      agrees s (loads s q d strides p) (reference s d strides p)

theorem correct (s : Spec) (good : s.valid) (es : List Edit)
    (h : chain s (base s) es) : Correct s (es.foldl change (base s)) := by
  have ok := checked s _ _ (start s) h
  exact ⟨ok,fun d st fit => ⟨disjointWrites _ _ _ good ok,fun p hp =>
    ⟨memory s _ d st p good ok hp,noWrap s _ d st p good ok fit,values s good es h d st p⟩⟩⟩

def Contract (s : Spec) (scalar proposed : String) :=
  s.valid ∧ scalar = C.original s ∧ Correct s (base s) ∧
  ∃ es : List Edit, chain s (base s) es ∧
    proposed = C.render s (es.foldl change (base s)) ∧ Correct s (es.foldl change (base s))

theorem certify (s : Spec) (scalar proposed : String) (parsed : Spec) (es : List Edit)
    (goal : parsed = s) (well : parsed.valid)
    (input : scalar = C.original parsed)
    (steps : chain parsed (base parsed) es)
    (output : proposed = C.render parsed (es.foldl change (base parsed))) :
    Contract s scalar proposed := by
  subst parsed
  exact ⟨well,input,correct _ well [] rfl,es,steps,output,correct _ well es steps⟩

end CLean.Numeric
