import Lean
import Native

namespace SQLite.Native
open CLean.Simd Scan

private theorem packList (p : UInt8 → Bool) (xs : List UInt8) :
    pack xs.length (fun i => p (xs[i]?.getD 0)) = Masks.pack p xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, pack, Masks.pack]
    simpa using congrArg (fun n => (p b).toNat + 2*n) ih

theorem armPack (p : UInt8 → Bool) (xs : List UInt8) (len : xs.length = 16) :
    arm p xs = Masks.movemask p xs := by
  rw [arm, bitsExact, Masks.movemask, ← packList, len]

theorem fullExact (a : Plan) (prev : Bool) (xs : List UInt8) :
    full a prev xs = Masks.block prev xs := by
  rw [full]
  split
  · rename_i len
    rw [high, armPack _ xs len, armPack _ xs len, armPack _ xs len]
    rfl
  · rfl

theorem masked (a : Plan) (fill : a.filler = 1) (prev : Bool) (xs : List UInt8)
    (short : xs.length < 64) :
    partialBlock a prev xs = (Masks.block prev xs).map Prod.fst := by
  rw [partialBlock, fill]
  rw [(maskedExact xs _ 1 (by omega) (fun i => Partial.live _ i short)).2]
  exact (Partial.conclude prev xs short).2

private theorem finishExact (a : Plan) (fill : a.filler = 1) (w i t : Nat) (p : Bool)
    (xs : List UInt8) : finishNative a w i t p xs = finish w i t p xs := by
  rw [finishNative,finish]
  split
  · rename_i h
    rw [masked a fill p xs h.2.2]
    cases Masks.block p xs <;> rfl
  · rfl

theorem refinement (a : Plan) (fill : a.filler = 1) (w i t : Nat) (p : Bool)
    (xs : List UInt8) : execute a w i t p xs = scan w i t p xs := by
  rw [execute,scan]
  split
  · rw [fullExact]
    cases Masks.block p (xs.take w) with
    | none => rfl
    | some pair =>
      obtain ⟨n,bit⟩ := pair
      simp only
      rw [refinement a fill]
  · exact finishExact a fill w i t p xs
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

theorem verify (a : Plan) (kernel lanes : String)
    (loop : kernel = loopText) (body : lanes = lanesText a) (fill : a.filler = 1) :
    Contract kernel lanes := by
  refine ⟨a,loop,body,?_,?_⟩
  · intro xs h
    exact (maskedExact xs _ a.filler (by omega) (fun j => Partial.live _ j h)).1
  intro w valid xs small
  dsimp only
  rw [refinement a fill]
  have safe := bounds w xs (by omega) (by omega) small
  exact ⟨correct w xs (by omega) (by omega),safe.1,safe.2.2⟩

end SQLite.Native
