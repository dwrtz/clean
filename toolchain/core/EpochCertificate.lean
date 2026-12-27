namespace Epoch
open LF CM CL Project

variable {n : Nat} {w : World n} {m : Meter w} {bus : Bus}
variable {i t root last : Nat} {b : Book} {p : Ticket m bus}

-- No admitted map execution is excluded just because it has growth.
-- Deferred collection is always a valid lifetime execution.
theorem realizable (m : Meter w) (bus : Bus) (i t : Nat) :
    ∃ b, Ledger m bus i t b := by
  induction t with
  | zero => exact ⟨_,.start⟩
  | succ t ih =>
    obtain ⟨b,h⟩ := ih
    by_cases eq : w.cap i t = w.cap i (t+1)
    · exact ⟨_,.same h eq⟩
    have bigger : w.cap i t < w.cap i (t+1) :=
      Nat.lt_of_le_of_ne (w.advances i (Nat.le_succ t)).larger eq
    by_cases zero : w.cap i t = 0
    · exact ⟨_,.first h zero (by omega)⟩
    exact ⟨_,.retire h (by omega) bigger (Nat.lt_succ_self t)⟩

-- An induction over every sweep in any prefix, including those before
-- the root was observed. Authorized frees always miss the captured block.
theorem never_paid (h : Ledger m bus i t b) (guard : p.held root last) (le : t ≤ last) :
    w.cap i root ∉ b.paid.map Old.cap := by
  induction h with
  | start => simp
  | same _ _ ih | first _ _ _ ih | retire _ _ _ _ ih => exact ih (by omega)
  | collect before s locked ih =>
    intro mem
    obtain ⟨g,paid,eq⟩ := List.mem_map.mp mem
    rcases (sweep_paid _ _ _ _).mp paid with ⟨wait,free⟩|prev
    · exact protect (retired_valid before g wait) eq.symm guard s (locked g wait) le free
    · exact ih le (List.mem_map.mpr ⟨g,prev,eq⟩)

theorem retained (h : Ledger m bus i t b) (guard : p.held root last)
    (begin_ : root ≤ t) (le : t ≤ last) (nz : 0 < w.cap i root) :
    w.cap i root ∈ live (w.cap i t) b ∧ w.cap i root ∉ b.paid.map Old.cap := by
  have mem := (accounted h).mem_iff.mpr (was_issued w i begin_ nz)
  have safe := never_paid h guard le
  exact ⟨(List.mem_append.mp mem).resolve_right safe,safe⟩

theorem exact_id (h : Ledger m bus i t b) (a : Nat) :
    (live (w.cap i t) b).count a + (b.paid.map Old.cap).count a =
    if a ∈ issued w i t then 1 else 0 := by
  rw [← List.count_append]
  have rec_ := (accounted h).count_eq a
  unfold allCaps at rec_
  rw [rec_]
  by_cases mem : a ∈ issued w i t
  · rw [if_pos mem]
    have low := List.count_pos_iff.mpr mem
    have high := List.nodup_iff_count.mp (identities w i t).1 a
    omega
  · rw [if_neg mem]
    exact List.count_eq_zero_of_not_mem mem

-- Under the owner's final exclusive barrier the destroy loop frees the
-- remaining live list. Its releases together with all prior sweeps are
-- precisely the successful publications, with no duplicate identity.
theorem destroy_exact (h : Ledger m bus i t b) :
    (allCaps (w.cap i t) b).Nodup ∧
    (allCaps (w.cap i t) b).length = publications w i t ∧
    ∀ a ∈ issued w i t, (allCaps (w.cap i t) b).count a = 1 := by
  have ids := identities w i t
  have perm := accounted h
  refine ⟨perm.nodup_iff.mpr ids.1,perm.length_eq.trans ids.2.1,?_⟩
  intro a mem
  simpa [allCaps,mem] using exact_id h a

theorem storage (h : Ledger m bus i t b) :
    bytes (live (w.cap i t) b) ≤ 2 * cost (w.cap i t) + 176 ∧
    (live (w.cap i t) b).length ≤ 56 ∧ b.paid.length ≤ 56 := by
  have total := bytes_perm (accounted h)
  have len := (destroy_exact h).2.1
  have count := bounded w i t
  have sum_ := sum_bytes w i t
  have e : bytes (allCaps (w.cap i t) b) =
      bytes (live (w.cap i t) b) + bytes (b.paid.map Old.cap) := by
    simp [allCaps,bytes]
  simp only [allCaps,List.length_append,List.length_map] at len
  omega

-- If all active samples come from clock loads following each retirement
-- increment, collection finishes in this pass, even with all slots in use.
theorem online (h : Ledger m bus i t b) (width : WidthOK n) (s : Scan bus t)
    (locked : ∀ g ∈ b.waiting, ∀ j, g.bump < s.time j)
    (bumped : ∀ g ∈ b.waiting, g.tag m < clock m (g.bump + 1))
    (fresh : ∀ j, bus.atCut j (s.time j) = 0 ∨
      ∃ u, bus.atCut j (s.time j) = clock m u ∧ ∀ g ∈ b.waiting, g.bump < u) :
    Ledger m bus i t ⟨[],b.waiting ++ b.paid⟩ := by
  have done := drained m bus width b s (by
    intro g mem j
    rcases fresh j with zero|⟨u,eq,late⟩
    · exact .inl zero
    · rw [eq]
      exact .inr (Nat.lt_of_lt_of_le (bumped g mem) (no_wrap m width (late g mem)).2.1))
  have result := Ledger.collect h s locked
  have e : sweep m b s.values = ⟨[],b.waiting ++ b.paid⟩ := by
    generalize sweep m b s.values = z at *
    cases z
    simp_all
  rw [e] at result
  exact result

-- Compose the M14 typed probe and public history with the M15 online
-- lifetime at every cut through the final observation, including while
-- stalled between loads. The reply can become visible after unpin.
theorem verified {log : List Event} {calls : World.Calls} {a k old start d : Nat}
    {offset : Nat → Nat} {r : Reply} (width : WidthOK n)
    (hist : World.History w last calls log) (pending : calls a = .pending start (.get k old))
    (began : start ≤ root) (ordered : World.OrderedLoads offset)
    (actual : w.cRead k old root offset = some (d,r)) (finish : root + offset d ≤ last)
    (guard : p.held root (root + offset d)) :
    d ≤ w.cap (k%n) root ∧ Linearizable (log ++ [.reply a r]) (w.state last) ∧
    ∀ u book, root ≤ u → u ≤ root + offset d → Ledger m bus (k%n) u book →
      0 < w.cap (k%n) root →
      (live (w.cap (k%n) u) book).count (w.cap (k%n) root) = 1 ∧
      (book.paid.map Old.cap).count (w.cap (k%n) root) = 0 ∧
      bytes (live (w.cap (k%n) u) book) ≤ 2 * cost (w.cap (k%n) u) + 176 := by
  rw [World.read_refinement width] at actual
  have bound := (w.read_point ordered actual).2.2.1
  refine ⟨bound, World.linearizable (World.History.read hist pending began ordered actual finish),?_⟩
  intro u book begin_ le ledger nz
  have safe := (retained ledger guard begin_ le nz).2
  have sum_ := exact_id ledger (w.cap (k%n) root)
  rw [if_pos (was_issued w _ begin_ nz),List.count_eq_zero_of_not_mem safe,Nat.add_zero] at sum_
  exact ⟨sum_,List.count_eq_zero_of_not_mem safe,(storage ledger).1⟩

end Epoch
