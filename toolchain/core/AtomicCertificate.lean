namespace LF
open CM Project CL

-- Relate every abstract commit to the physical shape transition. A store
-- leaves the chain alone, a growth adds exactly one fresh generation.
theorem chain_step {n : Nat} {b c : Tables} {action : Option (Op × Reply)}
    {s : Life.State} (open_ : s.closed = false) (step : Tick n b action c)
    (i : Nat) (size : Life.current s.live = (b i).f_cap) :
    ∃ t, Life.Step s t ∧ t.closed = false ∧ t.active = s.active ∧
      Life.current t.live = (c i).f_cap := by
  cases step with
  | idle => exact ⟨s,.unchanged open_,open_,rfl,size⟩
  | @write k v ok grant obj valid pub =>
    by_cases same : i = k % n
    · subst i
      rw [show CM.set b (k%n) obj (k%n) = obj by simp [CM.set]]
      cases pub with
      | zero _ | denied _ _ | store _ _ _ => exact ⟨s,.unchanged open_,open_,rfl,size⟩
      | grow nz need limit allowed run new =>
        have guard : Life.current s.live ≤ Life.guardCap := by rw [size]; exact limit
        refine ⟨Life.publish s,.grow open_ guard,open_,rfl,?_⟩
        change nextSize (Life.current s.live) = obj.f_cap
        rw [size,new]
    · exact ⟨s,.unchanged open_,open_,rfl,by simpa [CM.set,same] using size⟩

namespace World
variable {n : Nat} {w : World n} {i root last : Nat}

-- Follow the selected shard through every intervening commit. The physical
-- chain remains reachable and the captured block (if any) is still live.
theorem during {s : Life.State} (h : Life.Reached s) (open_ : s.closed = false)
    (active : 0 < s.active) (size : Life.current s.live = w.cap i root) (le : root ≤ last) :
    ∃ t, Life.Reached t ∧ Life.Busy s t ∧ t.closed = false ∧ t.active = s.active ∧
      Life.current t.live = w.cap i last ∧ (∀ g ∈ s.live, g ∈ t.live) ∧ t.freed = s.freed := by
  induction le with
  | refl => exact ⟨s,h,.refl _,open_,rfl,size,fun _ mem => mem,rfl⟩
  | @step u _ ih =>
    obtain ⟨v,hv,busy,op,count,cap,_,_⟩ := ih
    obtain ⟨t,st,good,nochange,linked⟩ := chain_step op (w.step u) i cap
    have span := Life.Busy.next busy (show 0 < v.active by omega) st
    have keep := Life.retained span
    exact ⟨t,.step hv st,span,good,nochange.trans count,linked,keep.2,keep.1⟩

theorem live_root (w : World n) (i root : Nat) :
    ∃ s, Life.Reached s ∧ s.closed = false ∧ 0 < s.active ∧
      Life.current s.live = w.cap i root := by
  let s : Life.State := {Life.start with active := 1}
  have init : Life.Reached s := .step .initial (.enter rfl)
  have zero : Life.current s.live = w.cap i 0 := by rw [cap,w.init]; rfl
  obtain ⟨t,h,_,op,c,z,_⟩ := during init rfl (Nat.zero_lt_succ 0) zero (Nat.zero_le root)
  exact ⟨t,h,op,by rw [c]; exact Nat.zero_lt_succ 0,z⟩

def cRead (w : World n) (k old root : Nat) (offset : Nat → Nat) :=
  let i := extractedRoute n k
  extracted (w.samples i root offset) (w.cap i root) k old

theorem read_refinement (width : WidthOK n) (w : World n) (k old root : Nat)
    (offset : Nat → Nat) : w.cRead k old root offset = w.read k old root offset := by
  simp only [cRead,extracted_route n k width,extracted_eq,read]

theorem progress (width : WidthOK n) (w : World n) (k old root : Nat)
    {offset : Nat → Nat} (ordered : OrderedLoads offset) :
    ∃ d r, w.cRead k old root offset = some (d,r) ∧ d ≤ w.cap (k%n) root := by
  rw [read_refinement width]
  exact w.bounded_read k old root ordered

-- A completed read can always be added to this public prefix. The cut is
-- synthesized, including when later writes have already responded.
theorem verified {log : List Event} {calls : Calls} {a k old start d : Nat}
    {offset : Nat → Nat} {r : Reply} (width : WidthOK n)
    (hist : History w last calls log) (pending : calls a = .pending start (.get k old))
    (began : start ≤ root) (ordered : OrderedLoads offset)
    (actual : w.cRead k old root offset = some (d,r)) (finish : root + offset d ≤ last) :
    d ≤ w.cap (k%n) root ∧
    Linearizable (log ++ [.reply a r]) (w.state last) ∧
    (∀ s, Life.Reached s → s.closed = false → 0 < s.active →
      Life.current s.live = w.cap (k%n) root →
      ∃ t, Life.Reached t ∧ Life.Busy s t ∧ Life.current t.live = w.cap (k%n) last ∧
        (∀ g ∈ s.live, g ∈ t.live) ∧ t.freed = s.freed ∧
        (t.live = [] ∨ Life.bytes t.live < 2 * (16 + 16 * w.cap (k%n) last))) := by
  rw [read_refinement width] at actual
  have point := w.read_point ordered actual
  refine ⟨point.2.2.1,linearizable (History.read hist pending began ordered actual finish),?_⟩
  intro s h op busy size
  obtain ⟨t,g,span,_,_,linked,kept,freed⟩ := during h op busy size (show root ≤ last by omega)
  refine ⟨t,g,span,linked,kept,freed,?_⟩
  rw [← linked]
  exact (Life.geometric (Life.chain g)).imp_right (fun a => a.2.2.2)

end World
end LF
