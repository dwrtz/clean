namespace Inc
variable {cfg : Mode}
open CL Project F_table_put CM LF

-- At stable shard boundaries the private generation, if any,
-- has the next distinct capacity. It is outside the collector's chain.
def privateCaps (s : State) : List Nat :=
  match s.draft with
  | .idle => []
  | _ => [nextSize s.root.f_cap]

def reserved (cfg : Mode) (o : Obj) (u : Nat) :=
  if beginInit cfg (unitSize o.f_cap) < u then [nextSize o.f_cap] else []

theorem private_exact {s : State} (h : Valid cfg s.root s.draft) :
    privateCaps s = reserved cfg s.root s.root.f_used := by
  obtain ⟨o,d⟩ := s
  rcases h.phase with ⟨z,empty⟩ | ⟨q,f,phase⟩
  · have n := h.good.2.2.2.1
    simp only at z empty n
    subst d
    simp only [privateCaps,reserved]
    rw [if_neg (by omega)]
  · simp only at f phase
    simp only [reserved,(unit_exact f).1]
    have := windows cfg q f.2.1
    cases phase with
    | idle lo => rw [if_neg (by omega)]; rfl
    | clearing a _ _ => rw [if_pos a]; rfl
    | moving => rw [if_pos (by omega)]; rfl

theorem rollback_exact {o : Obj} {d : Draft} {k v : Nat}
    (h : Valid cfg o d) (kw : k ≤ maxWord) (vw : v ≤ maxWord) (allow : Bool)
    (failed : (put cfg o d k v allow).1 = false) : (put cfg o d k v allow).2 = ⟨o,d⟩ :=
  (put_refines h kw vw allow).2.2 failed

-- Between stable states a successful direct write may acquire a successor
-- at the start of initialization. All later steps reuse this allocation.
theorem reserve_once (o : Obj) (u : Nat) :
    reserved cfg o (u+1) =
      (if u = beginInit cfg (unitSize o.f_cap) then [nextSize o.f_cap] else []) ++ reserved cfg o u := by
  unfold reserved
  by_cases eq : u = beginInit cfg (unitSize o.f_cap)
  · rw [if_pos eq,if_pos (by omega),if_neg (by omega)]; rfl
  rw [if_neg eq,List.nil_append]
  by_cases lt : beginInit cfg (unitSize o.f_cap) < u
  · rw [if_pos lt,if_pos (by omega)]
  rw [if_neg lt,if_neg (by omega)]

theorem transfer_ownership {o t : Obj} {d e : Draft} {k v : Nat} {allow : Bool}
    (before : Valid cfg o d) (after : Valid cfg t e) (nz : 0 < o.f_cap)
    (pub : Publish o k v allow true t) (changed : t.f_cap ≠ o.f_cap)
    (cnt : t.f_used = o.f_used + 1) :
    privateCaps ⟨o,d⟩ = [t.f_cap] ∧ privateCaps ⟨t,e⟩ = [] := by
  obtain ⟨q,f,_⟩ := before.phase.resolve_left (by intro h; omega)
  have lo := f.2.1
  have hi := bounds f before.good
  have size := (unit_exact f).2.1
  have clock := (deadline cfg f).2.2.2.2
  have win := windows cfg q lo
  have nextWin := windows cfg (unitSize (nextSize o.f_cap)) (by omega)
  rw [private_exact before,private_exact after]
  change reserved cfg o o.f_used = [t.f_cap] ∧ reserved cfg t t.f_used = []
  cases pub with
  | store => exact False.elim (changed rfl)
  | grow _ need _ _ _ new =>
    have := need.2
    unfold reserved
    rw [(unit_exact f).1,new,if_pos (by omega),if_neg (by omega)]
    exact ⟨rfl,rfl⟩

-- The M15 contiguous cost is exact again for the M18 allocation layout.
-- Include the private capacity in the accounting for exclusive teardown.
-- No published or already released identity can alias it on this shard.
theorem teardown {n : Nat} {w : World n} {m : Epoch.Meter w} {bus : Epoch.Bus}
    {i t : Nat} {b : Epoch.Book} {d : Draft} (ledger : Epoch.Ledger m bus i t b)
    (h : Valid cfg (w.tables t i) d) :
    let c := w.cap i t
    let pending := privateCaps ⟨w.tables t i,d⟩
    (pending ++ Epoch.allCaps c b).Nodup ∧
    (pending ++ Epoch.allCaps c b).length = Epoch.publications w i t + pending.length ∧
    Epoch.bytes (pending ++ Epoch.live c b) ≤ 2 * Epoch.cost c + 176 + Epoch.cost (nextSize c) := by
  obtain ⟨ids,len,_⟩ := Epoch.destroy_exact ledger
  have bound := (Epoch.storage ledger).1
  have big : w.cap i t < nextSize (w.cap i t) := by unfold nextSize; split <;> omega
  have ne : nextSize (w.cap i t) ∉ Epoch.allCaps (w.cap i t) b := by
    intro mem
    have lt := ((Epoch.identities w i t).2.2.1 _ ((Epoch.accounted ledger).mem_iff.mp mem)).2
    omega
  dsimp only
  rw [private_exact h]
  unfold reserved
  have add : ∀ x xs, Epoch.bytes (x :: xs) = Epoch.cost x + Epoch.bytes xs := by simp [Epoch.bytes]
  split
  · simp only [List.singleton_append,List.nodup_cons,List.length_cons,List.length_nil,add]
    exact ⟨⟨ne,ids⟩,by omega,by change Epoch.cost (nextSize (w.cap i t)) + _ ≤ _; omega⟩
  · simp only [List.nil_append,List.length_nil,Nat.add_zero]
    exact ⟨ids,len,by omega⟩

abbrev Row := Nat → State

def visible (s : Row) : Tables := fun j => (s j).root

-- One cut for a scalar write under a shard lock. The post-state includes
-- private work that no reader can observe. Other shards may interleave.
inductive Action (cfg : Mode) (n : Nat) (s : Row) : Option (Op × Reply) → Row → Prop
  | idle : Action cfg n s none s
  | write {k v : Nat} (valid : (Op.put k v).valid) (allow : Bool) :
      Action cfg n s (some (.put k v,.put (put cfg (s (k%n)).root (s (k%n)).draft k v allow).1))
        (CM.set s (k%n) (put cfg (s (k%n)).root (s (k%n)).draft k v allow).2)

structure Machine (cfg : Mode) (n : Nat) where
  rows : Nat → Row
  events : Nat → Option (Op × Reply)
  init : rows 0 = fun _ => ⟨Obj.empty,.idle⟩
  step : ∀ t, Action cfg n (rows t) (events t) (rows (t+1))

variable {n : Nat} {s z : Row} {act : Option (Op × Reply)}

theorem projects (a : Action cfg n s act z) (ok : ∀ i, Valid cfg (s i).root (s i).draft) :
    (∀ i, Valid cfg (z i).root (z i).draft) ∧ Tick n (visible s) act (visible z) := by
  cases a with
  | idle => exact ⟨ok,.idle⟩
  | @write k v valid allow =>
    have proof := put_refines (ok (k%n)) valid.1 valid.2 allow
    obtain ⟨grant,h⟩ := proof.2.1
    have p := proof.1
    constructor
    · intro i
      by_cases eq : i = k%n
      · simpa [CM.set,eq] using p
      · simpa [CM.set,eq] using ok i
    · have proj (x : State) : visible (CM.set s (k%n) x) =
          CM.set (visible s) (k%n) x.root := by
        funext j
        by_cases eq : j = k%n <;> simp [visible,CM.set,eq]
      rw [proj]
      exact Tick.write valid (allow:=grant) h

theorem Machine.valid (a : Machine cfg n) (t : Nat) : ∀ i, Valid cfg (a.rows t i).root (a.rows t i).draft := by
  induction t with
  | zero => rw [a.init]; exact fun _ => initial_valid
  | succ t ih => exact (projects (a.step t) ih).1

def Machine.world (a : Machine cfg n) : World n where
  tables t := visible (a.rows t)
  op := a.events
  init := by rw [a.init]; rfl
  step t := (projects (a.step t) (a.valid t)).2


-- The public history/lifetime argument is instantiated on the projection
-- of the concrete incremental transition, including failed early reserves.
theorem verified {a : Machine cfg n} {m : Epoch.Meter a.world} {bus : Epoch.Bus}
    {p : Epoch.Ticket m bus} {root last : Nat}
    {log : List Event} {calls : World.Calls} {id k old start d : Nat}
    {offset : Nat → Nat} {r : Reply} (width : WidthOK n)
    (hist : World.History a.world last calls log) (pending : calls id = .pending start (.get k old))
    (began : start ≤ root) (ordered : World.OrderedLoads offset)
    (actual : a.world.cRead k old root offset = some (d,r)) (finish_ : root + offset d ≤ last)
    (guard : p.held root (root + offset d)) :
    d ≤ a.world.cap (k%n) root ∧ Linearizable (log ++ [.reply id r]) (a.world.state last) ∧
    ∀ u b, root ≤ u → u ≤ root + offset d → Epoch.Ledger m bus (k%n) u b →
      0 < a.world.cap (k%n) root →
      let c := a.world.cap (k%n) u
      let private_ := privateCaps (a.rows u (k%n))
      (Epoch.live c b).count (a.world.cap (k%n) root) = 1 ∧
      (b.paid.map Epoch.Old.cap).count (a.world.cap (k%n) root) = 0 ∧
      (private_ ++ Epoch.allCaps c b).Nodup ∧
      Epoch.bytes (private_ ++ Epoch.live c b) ≤ 2 * Epoch.cost c + 176 + Epoch.cost (nextSize c) := by
  obtain ⟨bound,lin,lifetime⟩ := Epoch.verified width hist pending began ordered actual finish_ guard
  refine ⟨bound,lin,?_⟩
  intro u b after before ledger pos
  obtain ⟨live,notFreed,_⟩ := lifetime u b after before ledger pos
  have separate := teardown ledger (d := (a.rows u (k%n)).draft) (a.valid u (k%n))
  exact ⟨live,notFreed,separate.1,separate.2.2⟩

end Inc
