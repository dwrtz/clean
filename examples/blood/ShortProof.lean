import Lean
import ShortSource
import Count

namespace CLean.Short
open Simd Count

structure Obligations (a : Program) : Prop where
  highHit : a.hitShift < 64 ∧ join 0 1 a.hitShift = 2^32
  highLF : a.lfShift < 64 ∧ join 0 1 a.lfShift = 2^32
  lastLoad : 3 + a.displacement + 63 < 67
  incoming : a.borrow.read true = true
  unterminated : a.final.read true = true
  guardCarry : a.isa.guard.carries
  coverage : a.isa.guard.complete

private theorem shift {n : Nat} (h : n < 64 ∧ join 0 1 n = 2^32) : n = 32 := by
  have e := h.2
  rw [join, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h.1), Nat.zero_or] at e
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp e

private theorem keep {c : Carry} (h : c.read true = true) (p : Bool) : c.read p = p := by
  cases c <;> simp [Carry.read] at *

private theorem bits (isa : ISA) (f : Lanes) : isa.bits f = pack 32 f := by
  cases isa
  · rfl
  · exact neonExact f
  · exact pairExact f

private theorem folded (isa : ISA) (f : Nat → Lanes) (w : Nat) :
    wordAnd isa f w = pack 32 (laneAnd f w) := by
  induction w with
  | zero =>
    have full (n : Nat) : pack n (fun _ => true) = 2^n - 1 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pack, ih, Nat.pow_succ, Bool.toNat_true]
        have := Nat.two_pow_pos n
        omega
    rw [wordAnd, laneAnd, full]
  | succ w ih => rw [wordAnd, ih, bits, packAnd]; rfl

private theorem compareBytes (f : Nat → Lanes) (k w : Nat) :
    laneAnd f w k = (List.range w).all (fun j => f j k) := by
  induction w with
  | zero => rfl
  | succ w ih => simp [laneAnd, ih, List.range_succ]

private theorem scalarBytes (x : Input) (i w : Nat) :
    equal x i w = (List.range w).all (fun j => x.text (i+j) == x.key j) := by
  induction w with
  | zero => rfl
  | succ w ih => simp [equal, ih, List.range_succ]

def hit (x : Input) (i : Nat) := (List.range x.w).all (fun j => x.text (i+j) == x.key j)
def lf (x : Input) (i : Nat) := x.text i == 10

private theorem pieceBits {a : Program} (valid : Obligations a) (x : Input) (i : Nat) :
    piece a x i = pack 32 (fun k => hit x (i+k)) := by
  have d : a.displacement = 0 := by have := valid.lastLoad; omega
  have eq : laneAnd (cmp x i a.displacement) x.w = (fun k => hit x (i+k)) := by
    funext k
    rw [compareBytes]
    simp only [hit, cmp, load, d, Nat.add_zero, Nat.add_right_comm i _ k]
  unfold piece
  cases a.reduce <;> simp only [bits,folded,eq]

private theorem combine (f : Nat → Bool) (i : Nat) :
    join (pack 32 fun j => f (i+j)) (pack 32 fun j => f (i+32+j)) 32 =
      pack 64 (fun j => f (i+j)) := by
  rw [halves]
  congr 1
  funext j
  split
  · rfl
  · congr 1; omega

def mark (x : Input) (i : Nat) : Mark :=
  if x.text i = 10 then .lf else if hit x i then .hit else .other

def marks (x : Input) (i : Nat) : Nat → List Mark
  | 0 => []
  | n+1 => mark x i :: marks x (i+1) n

private theorem size (x : Input) (i n : Nat) : (marks x i n).length = n := by
  induction n generalizing i <;> simp_all [marks]

private theorem maskBits (m : Mark) (x : Input) (i n : Nat) :
    mask m (marks x i n) = pack n (fun j => decide (mark x (i+j) = m)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [marks, mask, ih, pack]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    split <;> simp_all

private theorem matchNotLF (x : Input) (ok : Allowed x) (i : Nat)
    (h : hit x i = true) : x.text i ≠ 10 := by
  have := List.all_eq_true.mp h 0 (List.mem_range.mpr ok.width.1)
  simp at this
  rw [this]
  exact (ok.literal 0 ok.width.1).1

private theorem masks (x : Input) (ok : Allowed x) (i : Nat) :
    mask .hit (marks x i 64) = pack 64 (fun j => hit x (i+j)) ∧
    mask .lf (marks x i 64) = pack 64 (fun j => lf x (i+j)) := by
  constructor <;> rw [maskBits] <;> congr 1 <;> funext j
  · cases e : hit x (i+j)
    · simp [mark,e]; split <;> decide
    · simp [mark,e,matchNotLF x ok _ e]
  · unfold mark lf
    by_cases h : x.text (i+j) = 10 <;> simp [h]
    rw [beq_eq_false_iff_ne.mpr h]; split <;> decide

private theorem divAnd (a b : Nat) : (a &&& b) / 2 = a/2 &&& b/2 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [← Nat.testBit_succ, Nat.testBit_and, Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ]

/-- Connect popcount(nl & ~diff) to Count's bit-at-a-time consumption.
    The complement has exactly the remaining width at every step. -/
theorem pop (xs : List Mark) (d : Nat) (small : d < 2^xs.length) :
    ones (mask .lf xs &&& (2^xs.length-1-d)) xs.length = cleared xs d := by
  induction xs generalizing d with
  | nil => rfl
  | cons m ms ih =>
    rw [List.length_cons, Nat.pow_succ] at small ⊢
    rw [ones, cleared, divAnd, mask]
    have bound : d/2 < 2^ms.length := by omega
    have a : ((if m = .lf then 1 else 0) + 2 * mask .lf ms) / 2 = mask .lf ms := by
      split <;> omega
    have b : (2^ms.length*2-1-d) / 2 = 2^ms.length-1-d/2 := by omega
    rw [a,b,ih _ bound,Nat.add_comm]
    congr 1
    rw [show 2 = 2^1 by rfl, Nat.and_mod_two_pow]
    by_cases h : m = .lf
    · simp only [h, if_true, true_and, Nat.pow_one,
        show (1 + 2 * mask .lf ms) % 2 = 1 by omega]
      rw [Nat.and_comm, Nat.and_one_is_mod]
      split <;> omega
    · simp [h]

private theorem popWord (xs : List Mark) (len : xs.length = 64) (d : UInt64) :
    popclear (mask .lf xs) d = cleared xs d.toNat := by
  have small : mask .lf xs < 2^64 := by
    have h : ∀ ys, mask .lf ys < 2^List.length ys := by
      intro ys
      induction ys with
      | nil => decide
      | cons y ys ih =>
        rw [mask, List.length_cons, Nat.pow_succ]
        split <;> omega
    exact len ▸ h xs
  have h := pop xs d.toNat (by rw [len]; exact d.toNat_lt)
  rw [len] at h
  rw [popclear, UInt64.toNat_and, UInt64.toNat_not, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt small]
  exact h

private theorem ordinary {a : Program} (valid : Obligations a) (x : Input) (ok : Allowed x)
    (i : Nat) (p : Bool) : twoPieces a x i p = scan p (marks x i 64) := by
  have len := size x i 64
  obtain ⟨ha,hb⟩ := masks x ok i
  unfold twoPieces nl
  rw [pieceBits valid, pieceBits valid, shift valid.highHit, shift valid.highLF,
    combine (hit x) i, ← ha, bits, bits]
  have f : (fun j => load x.text i j == 10) = (fun j => lf x (i+j)) := rfl
  have g : (fun j => load x.text (i+32) j == 10) = (fun j => lf x (i+32+j)) := rfl
  rw [f,g, combine (lf x) i, ← hb, keep valid.incoming, word _ len]
  have bd (m : Mark) : mask m (marks x i 64) < 2^64 := by
    rw [maskBits]; exact bound _ _
  have sub (l h : Nat) (hl : l < 2^64) (hh : h < 2^64) :
      a.isa.subtract p l h = subborrow p l h := by
    cases a.isa
    · rfl
    · exact armExact p l h hl hh
    · exact armExact p l h hl hh
  dsimp only
  rw [sub _ _ (bd _) (bd _)]
  dsimp only [subborrow]
  rw [popWord _ len]

private theorem noHits (x : Input) (i n : Nat)
    (none : ∀ k < n, hit x (i+k) = false) : scan false (marks x i n) = (0,false) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have tail := ih (i+1) (fun k hk => by
      rw [show i+1+k=i+(k+1) by omega]; exact none _ (by omega))
    have first := none 0 (by omega)
    simp only [Nat.add_zero] at first
    rw [marks, mark]
    split <;> simp [scan, tail, first]

theorem skipExact {g : Guard} {p : Bool} {w : Nat} {m : Lanes}
    (carry : g.carries) (every : g.complete) (skips : g.skip p w m) :
    p = false ∧ ∀ k < 64, m k = false := by
  cases g with
  | never => contradiction
  | empty multiple incoming test =>
    simp only [Guard.skip, Bool.and_eq_true, Bool.not_eq_true'] at skips
    rw [keep carry] at skips
    exact ⟨skips.1.2, test.allZero m every skips.2⟩

private theorem fusedLanes {a : Program} (valid : Obligations a) (x : Input) (i : Nat) :
    fusedMatches a x i = (fun k => hit x (i+k)) := by
  have d : a.displacement = 0 := by have := valid.lastLoad; omega
  funext k
  rw [fusedMatches, compareBytes]
  simp only [hit, cmp, load, d, ite_self, Nat.add_zero, Nat.add_right_comm i _ k]

private theorem fusedPack (f : Nat → Bool) (i : Nat) :
    fusedMask 32 (fun k => f (i+k)) = pack 64 (fun k => f (i+k)) := by
  rw [fusedMask, pairExact, pairExact]
  simp only [← Nat.add_assoc]
  exact combine f i

theorem blockExact {a : Program} (valid : Obligations a) (x : Input) (ok : Allowed x)
    (i : Nat) (p : Bool) : block a x i p = scan p (marks x i 64) := by
  rw [block]
  cases isa : a.isa with
  | avx2 | neon => exact ordinary valid x ok i p
  | fused g specialize =>
    have hc := valid.guardCarry
    have he := valid.coverage
    rw [isa, ISA.guard] at hc he
    simp only [fusedLanes valid]
    split
    · rename_i skips
      obtain ⟨hp, none⟩ := skipExact hc he skips
      rw [hp, noHits x i 64 none]
    · rw [← ordinary valid x ok, twoPieces, pieceBits valid, pieceBits valid,
        shift valid.highHit, shift valid.highLF, combine (hit x) i, fusedPack]
      unfold nl
      rw [bits, bits]
      change _ = (let lf := join (pack 32 fun j => lf x (i+j)) (pack 32 fun j => lf x (i+32+j)) 32
                  let ⟨d,q⟩ := a.isa.subtract (a.borrow.read p) lf (pack 64 fun j => hit x (i+j))
                  (popclear lf d, q))
      rw [combine (lf x) i, isa]
      have h : (fun k => load x.text i k == 10) = (fun j => lf x (i+j)) := rfl
      rw [h, fusedPack, ISA.subtract]

private theorem scanBound (xs : List Mark) (p : Bool) : (scan p xs).1 ≤ xs.length := by
  induction xs generalizing p with
  | nil => simp [scan]
  | cons m ms ih =>
    have := ih false
    have := p.toNat_le
    cases m <;> simp only [scan,List.length_cons]
    · exact Nat.le_succ_of_le (ih p)
    · exact Nat.le_succ_of_le (ih true)
    · omega

/-- Every start in the prefix is legal. Only pending and the accumulated
    count cross the cut, even if the last match extends beyond it. -/
private theorem cut (x : Input) (i n k : Nat) (p : Bool) (space : i+n+x.w ≤ x.n+1) :
    lines x i p (n+k) = (scan p (marks x i n)).1 +
      lines x (i+n) (scan p (marks x i n)).2 k := by
  induction n generalizing i p with
  | zero => simp [marks,scan]
  | succ n ih =>
    rw [Nat.succ_add, lines, marks, mark]
    have next := fun q => ih (i+1) q (by omega)
    have eq : i+n.succ = i+1+n := by omega
    rw [eq]
    split
    · rw [scan, next]
      simp only; omega
    · rw [occurs, decide_eq_true (show i+x.w ≤ x.n by omega), Bool.true_and]
      change lines x (i+1) (p || hit x i) (n+k) = _
      cases h : hit x i <;> simp [scan, next]

theorem tailExact {a : Program} (valid : Obligations a) (x : Input) (ok : Allowed x)
    (k i total : Nat) (p : Bool) (span : i+k = x.n) (acc : total ≤ i) :
    Tail a x i total p (total + lines x i p k) := by
  have limit := ok.length
  have width := ok.width
  induction k generalizing i total p with
  | zero =>
    rw [Nat.add_zero] at span
    subst i
    rw [lines]
    have h := Tail.done (a:=a) (x:=x) (p:=p) (total:=total) (by have := (a.final.read p).toNat_le; omega)
    rwa [keep valid.unterminated] at h
  | succ k ih =>
    have tickBound : (tick x i p).1 ≤ 1 := by
      unfold tick
      split
      · exact p.toNat_le
      · split <;> exact Nat.zero_le _
    have eq : total + lines x i p (k+1) =
        total + (tick x i p).1 + lines x (i+1) (tick x i p).2 k := by
      rw [lines,tick]
      by_cases h : x.text i = 10
      · simp [h, Nat.add_assoc]
      · by_cases enough : x.w ≤ x.n-i
        · simp [h,enough,occurs,show i+x.w ≤ x.n by omega,scalarBytes]
        · simp [h,enough,occurs,show ¬ i+x.w ≤ x.n by omega]
    rw [eq]
    exact .next (by omega) (by intros; omega) (by omega) (ih _ _ _ (by omega) (by omega))

theorem scanExact {a : Program} (valid : Obligations a) (x : Input) (ok : Allowed x)
    (k i total : Nat) (p : Bool) (span : i+k = x.n) (acc : total ≤ i) :
    Loop a x i total p (total + lines x i p k) := by
  have limit := ok.length
  have width := ok.width
  by_cases enough : x.w+63 ≤ x.n-i
  · have reads : Reads a x i := by
      have := valid.lastLoad
      exact ⟨⟨valid.highHit.1,valid.highLF.1⟩,by intros; omega,by intros; omega,by omega⟩
    have gain : (block a x i p).1 ≤ 64 := by
      rw [blockExact valid x ok]
      exact Nat.le_trans (scanBound _ _) (Nat.le_of_eq (size x i 64))
    have splitAt := cut x i 64 (k-64) p (by omega)
    rw [← blockExact valid x ok, Nat.add_sub_of_le (by omega : 64 ≤ k)] at splitAt
    rw [splitAt, ← Nat.add_assoc]
    exact .more (by omega) enough reads (by omega)
      (scanExact valid x ok (k-64) _ _ _ (by omega) (by omega))
  · exact .stop (by omega) (by omega) (tailExact valid x ok k i total p span acc)
termination_by k
decreasing_by omega

theorem certify (a : Program) (scalar vector : String)
    (s : a.scalar = scalar) (v : a.vector = vector) (valid : Obligations a) :
    Contract scalar vector := by
  refine ⟨a,s,v,?_⟩
  intro x ok
  have tail := tailExact valid x ok x.n 0 0 false (by simp) (by decide)
  have run := scanExact valid x ok x.n 0 0 false (by simp) (by decide)
  have width : a.isa.width x.w = x.w := by
    have := ok.width
    unfold ISA.width
    split
    · repeat' first | omega | split
    · rfl
  rw [Run, width]
  simpa only [reference, Nat.zero_add] using And.intro tail run

end CLean.Short
