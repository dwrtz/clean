
namespace RingProof

structure Reply where
  after : Ring
  ok : Bool
  out : List Word

def no (s : Ring) : Reply := ⟨s,false,[]⟩
def yes (s : Ring) : Reply := ⟨s,true,[]⟩
def Sound (s : Ring) (r : Reply) := Well r.after ∧ (r.ok = false → r = no s)

def moved (s : Ring) (k : Nat) : Ring :=
  ⟨⟨some s.pool.issued,s.len,k,s.xs,Vec.singleton s.pool.issued⟩,0⟩

def store (s : Ring) (xs : List Word) : Ring :=
  {s with len := s.len + xs.length, xs := s.xs ++ xs}

def rest (s : Ring) (n head : Nat) : Ring :=
  {s with len := s.len-n, head := head, xs := s.xs.drop n}

theorem moved_ok (s : Ring) (w : Well s) (need : Nat)
    (larger : s.cap < need) (fits : need ≤ limit) :
    Well (moved s (nextCap s.cap need)) ∧ need ≤ nextCap s.cap need := by
  obtain ⟨room,bytes,power,minimum,_⟩ := rounded s w need larger fits
  have old := w.own.space
  have max : nextCap s.cap need ≤ Vec.maxCap :=
    Nat.le_trans bytes (by decide : limit ≤ Vec.maxCap)
  refine ⟨⟨?_,bytes,Or.inr ⟨power,by simp [moved]; omega,minimum⟩⟩,room⟩
  constructor <;> simp [moved, Vec.singleton, w.own.initialized] <;> omega

theorem store_ok (s : Ring) (w : Well s) (xs : List Word)
    (room : s.len+xs.length ≤ s.cap) : Well (store s xs) := by
  have h := w.own
  exact ⟨⟨by simp [store,h.initialized],room,h.bytes,h.shape,h.ownership,h.age,h.ledger⟩,w.fits,w.form⟩

-- A write leaves every old slot unchanged and stores each new word at
-- precisely the physical address used by its scalar or two-span path.
theorem store_words (s : Ring) (w : Well s) (xs : List Word)
    (room : s.len+xs.length ≤ s.cap) (p : Code) (two : Bool) :
    (∀ j, j < s.len →
      cell (store s xs) ((s.head+j)%s.cap) = cell s ((s.head+j)%s.cap)) ∧
    (∀ j, j < xs.length →
      let a := addr p.mask two s.head s.len xs.length j s.cap
      a < s.cap ∧ cell (store s xs) a = xs[j]?) := by
  have ok := store_ok s w xs room
  have length := w.own.initialized
  constructor
  · intro j hj
    have lim : j < s.cap := by omega
    rw [cell_eq s w j lim]
    exact (cell_eq (store s xs) ok j lim).trans
      (List.getElem?_append_left (show j < s.xs.length by omega))
  · intro j hj
    obtain ⟨power,_,_⟩ := nonzero w (by omega)
    dsimp only
    refine ⟨addr_lt _ _ _ _ _ _ _ power (by omega) hj, ?_⟩
    rw [addr_eq _ _ _ _ _ _ _ power (by omega) hj,Nat.add_assoc]
    refine (cell_eq (store s xs) ok (s.len+j) (by change s.len+j < s.cap; omega)).trans ?_
    change (s.xs ++ xs)[s.len+j]? = _
    rw [List.getElem?_append_right (by omega),length,Nat.add_sub_cancel_left]

theorem rest_ok (s : Ring) (w : Well s) (n head : Nat) (hh : head < s.cap) :
    Well (rest s n head) := by
  obtain ⟨hp,_,minimum⟩ := nonzero w (by omega)
  have h := w.own
  have room := h.space
  exact ⟨⟨by simp [rest,h.initialized],by change s.len-n ≤ s.cap; omega,h.bytes,
           h.shape,h.ownership,h.age,h.ledger⟩,w.fits,Or.inr ⟨hp,hh,minimum⟩⟩

-- Contract uses logical lists. No statement in it depends on a copy strategy.
def reserveSpec (s : Ring) (need : Nat) (grant : Bool) : Reply :=
  if need ≤ s.cap then yes s
  else if need ≤ limit ∧ grant then yes (moved s (nextCap s.cap need)) else no s

-- A rejected allocation is an ordinary false result. An attempted invalid
-- read or double retirement is an execution fault (none).
def reserve (p : Code) (s : Ring) (need : Nat) (grant : Bool) : Option Reply :=
  if need ≤ s.cap then some (yes s)
  else if need > limit then some (no s)
  else if grant then
    let k := nextCap s.cap need
    let h := Vec.allocate s.pool
    match gather p s 0 s.len (bulk p s.len) with
    | none => none
    | some copied =>
      match Vec.retire s.ptr (if p.release then 1 else 0) h with
      | none => none
      | some pool => some (yes ⟨⟨some s.pool.issued,s.len,k,copied,pool⟩,0⟩)
  else some (no s)

theorem reserve_ok (inv : Vec.HasCopyInvariant) (p : Code) (releases : p.release = true)
    (s : Ring) (w : Well s) (need : Nat) (grant : Bool) :
    reserve p s need grant = some (reserveSpec s need grant) := by
  rw [reserve,reserveSpec]
  by_cases old : need ≤ s.cap
  · rw [if_pos old,if_pos old]
  rw [if_neg old,if_neg old]
  by_cases big : need > limit
  · rw [if_pos big, if_neg (by omega)]
  rw [if_neg big]
  have good : need ≤ limit := by omega
  cases grant with
  | false => simp
  | true =>
    have read := gather_ok inv p s w 0 s.len (bulk p s.len) (by omega)
    rw [List.drop_zero,List.take_of_length_le (by exact Nat.le_of_eq w.own.initialized)] at read
    simp only [good, releases, and_self, ↓reduceIte, read, Vec.release_after_copy _ w.own]
    rfl

theorem reserve_post (s : Ring) (w : Well s) (k : Nat) (g : Bool) :
    let r := reserveSpec s k g
    Sound s r ∧ r.after.xs = s.xs ∧ r.after.len = s.len ∧ (r.ok = true → k ≤ r.after.cap) := by
  unfold reserveSpec
  split
  next small => exact ⟨⟨w, by simp [yes]⟩,rfl,rfl,fun _ => small⟩
  next grow =>
    split
    next cond =>
      obtain ⟨valid,room⟩ := moved_ok s w k (by omega) cond.1
      exact ⟨⟨valid,by simp [yes]⟩,rfl,rfl,fun _ => room⟩
    · exact ⟨⟨w,fun _ => rfl⟩,rfl,rfl,by simp [no]⟩

end RingProof
