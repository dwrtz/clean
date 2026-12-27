namespace Inc
open Project F_table_put CL

-- Stop fixes the actual circular probe destination uniquely. Choice only
-- makes the math total on arbitrary inputs outside the invariant.
open Classical in
noncomputable def locate (x : Buf) (k : Nat) :=
  if h : ∃ i, Stop x k i then h.choose else 0

theorem found {x : Buf} (k : Nat) (room : count x x.size < x.size) :
    Stop x k (locate x k) := by
  have ex := exists_stop k room
  rw [locate,dif_pos ex]
  exact ex.choose_spec

theorem unique {x : Buf} {k i : Nat} (room : count x x.size < x.size)
    (s : Stop x k i) : locate x k = i := stop_unique (found _ room) s

structure Pair where
  keys : Buf
  vals : Buf

def blank (n : Nat) : Pair := ⟨Buf.zero n,Buf.zero n⟩

noncomputable def add (p : Pair) (k v : Nat) : Pair :=
  let i := locate p.keys k
  ⟨p.keys.put i k,p.vals.put i v⟩

def Prefix (o : Obj) (n j : Nat) (p : Pair) :=
  Image o n j p.keys p.vals

variable {o : Obj} {p : Pair} {n a j k v i : Nat}

theorem start (o : Obj) (n : Nat) (fits : n ≤ maxWord/8) : Prefix o n 0 (blank n) := by
  refine ⟨rfl,rfl,?_,?_,ordered_zero _,count_zero _ _,?_⟩
  · simp [blank,Buf.zero,Buf.ok,fits]
  · simp [blank,Buf.zero,Buf.ok,fits]
  · simp [blank,Buf.zero,Entry]
    grind

theorem room (h : Prefix o n j p) (small : j < n) :
    count p.keys p.keys.size < p.keys.size := by
  rw [h.1,h.2.2.2.2.2.1]
  exact Nat.lt_of_le_of_lt (count_le _ _) small

noncomputable def advance (o : Obj) (j : Nat) (p : Pair) : Pair :=
  let key := o.f_keys.buf.data j
  if key = 0 then p else add p key (o.f_values.buf.data j)

theorem advance_ok (good : Good o) (bigger : o.f_cap < n)
    (valid : Prefix o n j p) (pos : j < o.f_cap) :
    Prefix o n (j+1) (advance o j p) := by
  have kj := Nat.lt_of_lt_of_eq pos good.2.1.symm
  have vj := Nat.lt_of_lt_of_eq pos good.2.2.1.symm
  simp only [advance]
  split
  · rename_i z
    exact skip valid z
  · rename_i nz
    have miss := missing valid good.2.2.2.2.2 kj nz
    have probe := found (o.f_keys.buf.data j) (room valid (by omega))
    have empty := probe.2.resolve_right (fun eq =>
      miss _ ⟨nz,_,Nat.lt_of_lt_of_eq (stop_lt probe) valid.1,eq,rfl⟩)
    exact copy_one valid (good.1.1.2.2 _ kj) (good.1.2.1.2.2 _ vj) nz probe empty miss

noncomputable def transfer (o : Obj) (p : Pair) (a : Nat) : Nat → Pair
  | 0 => p
  | d+1 => advance o (a+d) (transfer o p a d)

theorem transfer_ok (good : Good o) (bigger : o.f_cap < n)
    (img : Prefix o n a p) {d : Nat} (safe : a + d ≤ o.f_cap) :
    Prefix o n (a+d) (transfer o p a d) := by
  induction d with
  | zero => exact img
  | succ d ih => exact advance_ok good bigger (ih (by omega)) safe

-- An update outside the copied prefix cannot affect any prefix entry.
theorem after_count (x : Buf) (k : Nat) (b : j ≤ i) :
    count (x.put i k) j = count x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [count,count,Buf.put_other _ _ _ _ (by omega),ih (by omega)]

theorem outside (img : Prefix o n j p) (b : j ≤ i) (k v : Nat) :
    Prefix (wrote o i k v) n j p := by
  obtain ⟨sx,sy,ox,oy,ord,num,pairs⟩ := img
  refine ⟨sx,sy,ox,oy,ord,by rw [num]; exact (after_count _ _ b).symm,?_⟩
  intro x y
  rw [pairs]
  simp only [Entry,wrote,changed]
  constructor
  · rintro ⟨nz,r,lt,key,val⟩
    exact ⟨nz,r,lt,by rw [Buf.put_other _ _ _ _ (by omega),key],
      by rw [Buf.put_other _ _ _ _ (by omega),val]⟩
  · rintro ⟨nz,r,lt,key,val⟩
    rw [Buf.put_other _ _ _ _ (by omega)] at key val
    exact ⟨nz,r,lt,key,val⟩

-- For a slot already behind the cursor, a direct write must also change
-- the shadow. This includes the first insertion into a scanned hole.
theorem prefix_write (good : Good o) (nz : k ≠ 0) (s : Stop o.f_keys.buf k i)
    (behind : i < j) (within : j ≤ o.f_cap) (v x y : Nat) :
    Entry (o.f_keys.buf.put i k) (o.f_values.buf.put i v) j x y ↔
    (x = k ∧ y = v) ∨ (x ≠ k ∧ Entry o.f_keys.buf o.f_values.buf j x y) := by
  constructor
  · rintro ⟨key,r,lt,e,f⟩
    by_cases eq : r = i
    · subst r
      rw [Buf.put_same] at e f
      exact .inl ⟨e.symm,f.symm⟩
    rw [Buf.put_other _ _ _ _ eq] at e f
    have rlt : r < o.f_keys.buf.size := Nat.lt_of_lt_of_eq (by omega) good.2.1.symm
    exact .inr ⟨fun same => eq (stop_key good.2.2.2.2.2 nz s rlt (e.trans same)),key,r,lt,e,f⟩
  · rintro (⟨rfl,rfl⟩ | ⟨ne,nz',r,lt,e,f⟩)
    · exact ⟨nz,i,behind,Buf.put_same _ _ _,Buf.put_same _ _ _⟩
    have diff : r ≠ i := by
      intro same
      subst r
      exact s.2.elim (fun z => nz' (e.symm.trans z)) (fun old => ne (e.symm.trans old))
    exact ⟨nz',r,lt,(Buf.put_other _ _ _ _ diff).trans e,(Buf.put_other _ _ _ _ diff).trans f⟩

theorem inside (good : Good o) (nz : k ≠ 0) (kw : k ≤ maxWord) (vw : v ≤ maxWord)
    (s : Stop o.f_keys.buf k i) (img : Prefix o n j p)
    (behind : i < j) (within : j ≤ o.f_cap) (bigger : o.f_cap < n) :
    Prefix (wrote o i k v) n j (add p k v) := by
  have seek := found k (room img (by omega))
  obtain ⟨sx,sy,ox,oy,ord,num,pairs⟩ := img
  have same : p.keys.data (locate p.keys k) = 0 ↔ o.f_keys.buf.data i = 0 := by
    constructor
    · intro z
      apply s.2.resolve_right
      intro eq
      obtain ⟨_,r,lt,e,_⟩ := (pairs k _).mpr ⟨nz,i,behind,eq,rfl⟩
      rw [stop_key ord nz seek (by omega) e,z] at e
      exact nz e.symm
    · intro z
      apply seek.2.resolve_right
      intro eq
      obtain ⟨_,r,lt,e,_⟩ := (pairs k _).mp
        ⟨nz,_,Nat.lt_of_lt_of_eq (stop_lt seek) sx,eq,rfl⟩
      exact absent good nz s z _ ⟨nz,r,by omega,e,rfl⟩
  refine ⟨sx,sy,Buf.ok_put ox _ kw,Buf.ok_put oy _ vw,ordered_put ord nz seek,?_,?_⟩
  · simp only [wrote,changed,add,count_put behind nz,
      count_put (Nat.lt_of_lt_of_eq (stop_lt seek) sx) nz,num,same]
  · intro x y
    have h := entry_put (c:=p.vals) v x y ord nz seek
    rw [sx,pairs] at h
    exact h.trans (prefix_write good nz s behind within v x y).symm

end Inc
