namespace Inc
variable {cfg : Mode}
open CL LF CM Project F_table_put

-- The private allocation is either absent, partly initialized (only its
-- zeroed length is meaningful), or ready for probing. Never read a raw pair.
inductive Draft where
  | idle
  | clearing (zeros : Nat)
  | moving (p : Pair)

inductive Phase (cfg : Mode) (o : Obj) (q : Nat) : Draft → Prop
  | idle (low : o.f_used ≤ beginInit cfg q) : Phase cfg o q .idle
  | clearing (a : beginInit cfg q < o.f_used) (b : o.f_used < beginCopy cfg q) (fits : o.f_cap ≤ maxOld) :
      Phase cfg o q (.clearing (initStart cfg q o.f_used))
  | moving {p} (a : beginCopy cfg q ≤ o.f_used) (fits : o.f_cap ≤ maxOld)
      (img : Prefix o (nextSize o.f_cap) (copyStart cfg q o.f_used) p) :
      Phase cfg o q (.moving p)

structure Valid (cfg : Mode) (o : Obj) (d : Draft) : Prop where
  good : Good o
  phase : (o.f_cap = 0 ∧ d = .idle) ∨
    ∃ q, Form o.f_cap q ∧ Phase cfg o q d

variable {o : Obj} {q i k v : Nat} {d : Draft}

theorem initial_valid : Valid cfg Obj.empty .idle := ⟨good_empty,.inl ⟨rfl,rfl⟩⟩

theorem bounds (f : Form o.f_cap q) (g : Good o) : o.f_used < 4*q := by
  have h := (unit_exact f).2.1
  have := g.2.2.2.1
  unfold Form at f
  omega

theorem ready (phase : Phase cfg o q d) (f : Form o.f_cap q) (a : beginCopy cfg q ≤ o.f_used) :
    ∃ p, d = .moving p ∧ o.f_cap ≤ maxOld ∧
      Prefix o (nextSize o.f_cap) (copyStart cfg q o.f_used) p := by
  have hi := windows cfg q f.2.1
  cases phase with
  | idle | clearing => omega
  | moving _ fits img => exact ⟨_,rfl,fits,img⟩

theorem no_gap (phase : Phase cfg o q d)
    (a : beginInit cfg q ≤ o.f_used) (b : o.f_used < beginCopy cfg q) :
    (d = .idle ∧ initStart cfg q o.f_used = 0) ∨
      d = .clearing (initStart cfg q o.f_used) := by
  cases phase with
  | idle lo => exact .inl ⟨rfl,by rw [initStart,Nat.le_antisymm a lo,Nat.sub_self,Nat.zero_mul]⟩
  | clearing => exact .inr rfl
  | moving => omega

def warm (cfg : Mode) (q u n : Nat) : Draft :=
  let stop := initEnd cfg q u n
  if stop = n then .moving (blank n) else .clearing stop

theorem init_step (f : Form o.f_cap q) (fits : o.f_cap ≤ maxOld)
    (a : beginInit cfg q ≤ o.f_used) (b : o.f_used < beginCopy cfg q) (fresh : o.f_keys.buf.data i = 0) (k v : Nat) :
    Phase cfg (wrote o i k v) q (warm cfg q o.f_used (nextSize o.f_cap)) := by
  have end_ := setup f fits a b
  have count' : (wrote o i k v).f_used = o.f_used + 1 := by simp [wrote,fresh]
  have size := (unit_exact f).2.2.2
  simp only [warm]
  by_cases last : o.f_used + 1 = beginCopy cfg q
  · rw [if_pos (end_.2.2.2.2.2.1 last)]
    apply Phase.moving (o := wrote o i k v) (q := q) (by omega) fits
    rw [show copyStart cfg q (wrote o i k v).f_used = 0 by simp [copyStart,count',last]]
    exact start _ _ (double f fits).2
  · have short := end_.2.2.2.2.1 (by omega)
    have ne : initEnd cfg q o.f_used (nextSize o.f_cap) ≠ nextSize o.f_cap := by
      rw [short]
      cases cfg <;> simp only [initStart,beginInit,beginCopy,initSteps,copySteps,initStep,copyStep,initDiv,copyDiv] at * <;> omega
    rw [if_neg ne,short,← count']
    exact .clearing (by omega) (by omega) fits

open Classical in
noncomputable def mirrorPut (cfg : Mode) (p : Pair) (i q u k v : Nat) : Pair :=
  if mirror cfg i q u then add p k v else p

theorem mirror_test (i q u : Nat) : mirror cfg i q u ↔ i < copyStart cfg q u := by
  cases cfg <;> simp only [mirror,copyStart,copyStep,copyDiv] <;> omega

theorem mirrored (g : Good o) (kw : k ≤ maxWord) (vw : v ≤ maxWord)
    (nz : k ≠ 0) (s : Stop o.f_keys.buf k i) {p : Pair}
    (f : Form o.f_cap q) (a : beginCopy cfg q ≤ o.f_used)
    (img : Prefix o (nextSize o.f_cap) (copyStart cfg q o.f_used) p) :
    Prefix (wrote o i k v) (nextSize o.f_cap) (copyStart cfg q o.f_used)
      (mirrorPut cfg p i q o.f_used k v) := by
  have b := slice f a (bounds f g)
  have big := (unit_exact f).2.2.2
  have c := f.1
  unfold mirrorPut
  split
  · rename_i yes
    exact inside g nz kw vw s img yes.2 (by omega) (by omega)
  · rename_i no
    exact outside img (by rw [mirror_test] at no; omega) _ _

-- The operation commits at the old slot. Finish the mirror cfg and next
-- chunk before releasing the lock to the next writer.
noncomputable def maintain (cfg : Mode) (o : Obj) (d : Draft) (q i k v : Nat) : Draft :=
  let u := o.f_used
  let n := nextSize o.f_cap
  if beginCopy cfg q ≤ u then
    let p := match d with
      | .moving x => x
      | _ => blank 0 -- unreachable by ready
    let paired := mirrorPut cfg p i q u k v
    let a := copyStart cfg q u
    .moving (if o.f_keys.buf.data i = 0 then
      transfer (wrote o i k v) paired a (copyEnd cfg q u o.f_cap - a) else paired)
  else if o.f_keys.buf.data i = 0 ∧ beginInit cfg q ≤ u then warm cfg q u n else d

theorem maintained (phase : Phase cfg o q d) (g : Good o) (f : Form o.f_cap q)
    (kw : k ≤ maxWord) (vw : v ≤ maxWord) (nz : k ≠ 0) (s : Stop o.f_keys.buf k i)
    (space_ : o.f_keys.buf.data i = 0 → o.f_used < o.f_cap/2)
    (reserved : o.f_keys.buf.data i = 0 → o.f_used = beginInit cfg q → o.f_cap ≤ maxOld) :
    Phase cfg (wrote o i k v) q (maintain cfg o d q i k v) := by
  have fits := (unit_exact f).2.1
  have qpos := f.2.1
  simp only [maintain]
  split
  · rename_i a
    obtain ⟨p,eq,ok,img⟩ := ready phase f a
    subst d
    have pair := mirrored g kw vw nz s f a img
    have gs := (written g nz kw vw s space_).1
    have sl := slice f a (bounds f g)
    have cap := f.1
    have big := (unit_exact f).2.2.2
    have used : (wrote o i k v).f_used =
      o.f_used + if o.f_keys.buf.data i = 0 then 1 else 0 := rfl
    apply Phase.moving (o := wrote o i k v) (q := q) (by split at used <;> omega) ok
    split
    · rename_i z
      have last := space_ z
      have end_ := sl.2.2.2.2.1 (by omega)
      rw [if_pos z] at used
      have eq' : copyStart cfg q (wrote o i k v).f_used =
          copyStart cfg q o.f_used + (copyEnd cfg q o.f_used o.f_cap - copyStart cfg q o.f_used) := by
        rw [used]; omega
      rw [eq']
      exact transfer_ok gs (show (wrote o i k v).f_cap < nextSize o.f_cap from
        show o.f_cap < nextSize o.f_cap by omega) pair (by change _ ≤ o.f_cap; omega)
    · rename_i z
      rw [if_neg z,Nat.add_zero] at used
      rw [used]
      exact pair
  · rename_i low
    split
    · rename_i new_
      have ok : o.f_cap ≤ maxOld := by
        cases phase with
        | idle => exact reserved new_.1 (by omega)
        | clearing _ _ h | moving _ h _ => exact h
      exact init_step f ok new_.2 (by omega) new_.1 k v
    · rename_i no
      have used : (wrote o i k v).f_used =
          o.f_used + if o.f_keys.buf.data i = 0 then 1 else 0 := rfl
      cases phase with
      | idle => exact .idle (by split at used <;> omega)
      | moving => omega
      | clearing a b fits =>
        have same : (wrote o i k v).f_used = o.f_used := by split at used <;> omega
        rw [← same]
        exact .clearing (by omega) (by omega) fits
end Inc
