
namespace RingProof

abbrev Word := Vec.Word
structure Code where
  mask : Bool
  split : Bool
  cutoff : Nat
  release : Bool

structure Ring extends Vec.State where
  head : Nat

structure Well (s : Ring) : Prop where
  own : Vec.Valid s.toState
  fits : s.cap ≤ limit
  form : (s.cap = 0 ∧ s.head = 0) ∨ (Pow s.cap ∧ s.head < s.cap ∧ 4 ≤ s.cap)

def blank (epoch : Nat) : Ring := ⟨Vec.empty epoch,0⟩

theorem blank_ok (e : Nat) : Well (blank e) :=
  ⟨Vec.valid_empty e, Nat.zero_le _, Or.inl ⟨rfl,rfl⟩⟩

theorem nonzero {s : Ring} (w : Well s) (p : 0 < s.cap) :
    Pow s.cap ∧ s.head < s.cap ∧ 4 ≤ s.cap := w.form.resolve_left (fun h => by omega)

-- The fuel is a proof bound, not a C runtime counter.
def grow (need : Nat) : Nat → Nat → Nat
  | 0,c => c
  | fuel+1,c => if c < need then grow need fuel (c*2) else c

def nextCap (c k : Nat) := grow k 61 (if c = 0 then 4 else c)

theorem grow_ok (need fuel c e : Nat) (size : need ≤ limit) (shape : c = 2^e)
    (low : 4 ≤ c) (high : c ≤ limit) (enough : 61 ≤ e + fuel)
    (prev : c = 4 ∨ c/2 < need) :
    let k := grow need fuel c
    need ≤ k ∧ k ≤ limit ∧ Pow k ∧ 4 ≤ k ∧ (k = 4 ∨ k/2 < need) := by
  induction fuel generalizing c e with
  | zero =>
    have le : limit ≤ c := by
      rw [shape]
      exact Nat.pow_le_pow_right (by decide) (by omega : 61 ≤ e)
    exact ⟨by unfold grow; omega,high,⟨e,shape⟩,low,prev⟩
  | succ fuel ih =>
    rw [grow]
    split
    next small =>
      have p : 2^e < (2:Nat)^61 := by rw [← shape]; exact Nat.lt_of_lt_of_le small size
      have ex := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:Nat))).mp p
      have sn : c*2 = 2^(e+1) := by rw [Nat.pow_succ,shape]
      have good : c*2 ≤ limit := by
        rw [sn]
        exact Nat.pow_le_pow_right (by decide) (by omega : e+1 ≤ 61)
      exact ih (c*2) (e+1) sn (by omega) good (by omega) (Or.inr (by omega))
    next ok => exact ⟨by omega,high,⟨e,shape⟩,low,prev⟩

theorem rounded (s : Ring) (w : Well s) (need : Nat) (larger : s.cap < need)
    (fits : need ≤ limit) :
    let k := nextCap s.cap need
    need ≤ k ∧ k ≤ limit ∧ Pow k ∧ 4 ≤ k ∧ (k = 4 ∨ k/2 < need) := by
  unfold nextCap
  split
  · exact grow_ok need 61 4 2 fits rfl (by decide) (by decide) (by decide) (Or.inl rfl)
  · obtain ⟨⟨e,hp⟩,_,lo⟩ := nonzero w (by omega)
    exact grow_ok need 61 s.cap e fits hp lo w.fits (by omega) (Or.inr (by omega))

-- An address in the circular allocation maps back to a logical word. A slot
-- outside the live prefix is intentionally undefined.
def logical (head cap a : Nat) := if head ≤ a then a-head else cap-head+a

def cell (s : Ring) (a : Nat) : Option Word :=
  if a < s.cap then s.xs[logical s.head s.cap a]? else none

theorem cell_eq (s : Ring) (w : Well s) (i : Nat) (hi : i < s.cap) :
    cell s ((s.head+i) % s.cap) = s.xs[i]? := by
  obtain ⟨pw,hh,_⟩ := nonzero w (by omega)
  rw [cell, if_pos (Nat.mod_lt _ (by omega : 0 < s.cap))]
  have back : logical s.head s.cap ((s.head+i)%s.cap) = i := by
    rw [← idx_eq false _ _ pw, idx_offset false _ _ _ pw hh (by omega)]
    unfold logical
    split <;> split <;> omega
  rw [back]

def bulk (p : Code) (n : Nat) := p.split && decide (p.cutoff ≤ n)

-- The two-segment intrinsic is represented by reading its two contiguous
-- address intervals in order. The scalar path reads one circular slot at a time.
def gather (p : Code) (s : Ring) (off n : Nat) (two : Bool) :=
  Vec.writeLoop (fun j => cell s (addr p.mask two s.head off n j s.cap))
    1 n n (n+1) 0 []

theorem gather_ok (inv : Vec.HasCopyInvariant) (p : Code) (s : Ring) (w : Well s)
    (off n : Nat) (two : Bool) (live : off+n ≤ s.len) :
    gather p s off n two = some ((s.xs.drop off).take n) := by
  have hlen := w.own.initialized
  have room := w.own.space
  have cap := w.own.bytes
  have desired : ((s.xs.drop off).take n).length = n := by
    rw [List.length_take,List.length_drop]
    omega
  have body : ∀ j, 0 ≤ j → j < n →
      cell s (addr p.mask two s.head off n j s.cap) = ((s.xs.drop off).take n)[j]? := by
    intro j _ hj
    have pw := (nonzero w (by omega)).1
    rw [addr_eq _ _ _ _ _ _ _ pw (by omega) hj,Nat.add_assoc,
        cell_eq s w (off+j) (by omega),List.getElem?_take,if_pos hj,List.getElem?_drop]
  simpa [gather] using Vec.writeLoop_ok inv
    (fun j => cell s (addr p.mask two s.head off n j s.cap)) _ n n desired
    (by omega) (by omega) (n+1) 0 (by omega) (by omega) body

end RingProof
