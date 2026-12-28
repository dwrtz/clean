/- The public binder supplies the eight guards and offsets in Slots.
   rev is the stack of unmatched opening tokens, newest first. -/
namespace Scan

inductive Prefix : UInt64 → List UInt64 → List (UInt64 × UInt64) → Prop where
  | initial : Prefix 0 [] []
  | atom : Prefix n rev ps → ¬ Slots.tokens n → Prefix (n+1) rev ps
  | push : Prefix n rev ps → ¬ Slots.tokens n → ¬ Slots.delimiters (UInt64.ofNat rev.length) →
      Prefix (n+1) (n::rev) ps
  | pop : Prefix n (i::rev) ps → ¬ Slots.tokens n → Prefix (n+1) rev ((i,n)::ps)

structure Live (n : UInt64) (rev : List UInt64) (ps : List (UInt64 × UInt64)) : Prop where
  count : n.toNat ≤ 65536
  depth : rev.length ≤ 96
  stack : ∀ i ∈ rev, i.toNat < n.toNat
  pairs : ∀ p ∈ ps, p.1.toNat < p.2.toNat ∧ p.2.toNat < n.toNat

theorem capacity (n : UInt64) :
    (¬ Slots.tokens n ↔ n.toNat < 65536) ∧
    (¬ Slots.delimiters n ↔ n.toNat < 96) ∧
    (¬ Slots.statements n ↔ n.toNat < 512) ∧
    (¬ Slots.functions n ↔ n.toNat < 256) := by
  simp only [Slots.tokens, Slots.delimiters, Slots.statements, Slots.functions,
    ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat, UInt32.toNat_toUInt64,
    UInt32.toNat_ofNat]
  omega

private theorem grow {n : UInt64} (ok : ¬ Slots.tokens n) :
    (n+1).toNat = n.toNat+1 ∧ (n+1).toNat ≤ 65536 := by
  have limit := (capacity n).1.mp ok
  rw [UInt64.toNat_add, UInt64.toNat_one]
  omega

theorem invariant {n rev ps} (h : Prefix n rev ps) : Live n rev ps := by
  induction h with
  | initial => constructor <;> simp
  | @atom n rev ps _ ok ih =>
    obtain ⟨next,limit⟩ := grow ok
    refine ⟨limit,ih.depth,fun i hi => ?_,fun p hp => ?_⟩
    · have := ih.stack i hi; omega
    · have := ih.pairs p hp; omega
  | @push n rev ps _ ok room ih =>
    obtain ⟨next,limit⟩ := grow ok
    have safe := (capacity _).2.1.mp room
    have := ih.depth
    rw [UInt64.toNat_ofNat'] at safe
    refine ⟨limit,by simp only [List.length_cons]; omega,fun i hi => ?_,fun p hp => ?_⟩
    · rcases List.mem_cons.mp hi with rfl | hold
      · omega
      · have := ih.stack i hold; omega
    · have := ih.pairs p hp; omega
  | @pop n i rev ps _ ok ih =>
    obtain ⟨next,limit⟩ := grow ok
    have depth := ih.depth
    rw [List.length_cons] at depth
    refine ⟨limit,by omega,fun j hj => ?_,fun p hp => ?_⟩
    · have := ih.stack j (by simp [hj]); omega
    · rcases List.mem_cons.mp hp with rfl | hold
      · exact ⟨ih.stack i (by simp),by simp [next]⟩
      · have := ih.pairs p hold; omega

/-- A matched group advances the cursor strictly, stays at or before
    the end of the token array and decreases the number of tokens left. -/
theorem peer {n rev ps} (h : Prefix n rev ps) (i j : UInt64) (pair : (i,j) ∈ ps) :
    ¬ Slots.beyond j n ∧ (Slots.skip j).toNat = j.toNat+1 ∧
    Slots.skip j = Slots.advance j ∧ Slots.skip j = Slots.after j ∧
    (Slots.skip j).toNat ≤ n.toNat ∧ n.toNat - (Slots.skip j).toNat < n.toNat - i.toNat := by
  have hi := (invariant h).pairs (i,j) pair
  have := (invariant h).count
  refine ⟨?_,?_,rfl,rfl,?_,?_⟩ <;>
    simp only [Slots.beyond, Slots.skip, UInt64.toNat_add,
    UInt64.toNat_one, ge_iff_le, UInt64.le_iff_toNat_le] at * <;>
    omega

end Scan
