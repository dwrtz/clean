import Init

namespace CLean.WorkQueue

/- An immutable, finite traversal supplies tokens for discovering entries
   and for processing them. A job owns the remaining tokens in its subtree.
   An active worker owns a concatenated batch. The empty list still holds
   its worker slot until the completion transition under the queue lock.
   Only successful traversals are modelled. -/
abbrev Job := List Nat

structure State where
  head : Nat
  ready : List Job
  active : List Job
  done : Job

def Safe (s : State) : Prop := s.head < 64 ∧ s.ready.length ≤ 64 ∧ s.active.length ≤ 6

def total (s : State) (id : Nat) : Nat :=
  s.ready.flatten.count id + s.active.flatten.count id + s.done.count id

def fuel (s : State) : Nat :=
  3 * (s.ready.flatten.length + s.active.flatten.length) + 2 * s.ready.length + s.active.length

inductive Step : State → State → Prop
  | take (h : Nat) (batch rest workers : List Job) (done : Job)
      (size : 1 ≤ batch.length ∧ batch.length ≤ 4) (free : workers.length < 6) :
      Step ⟨h, batch ++ rest, workers, done⟩
        ⟨(h + batch.length) % 64, rest, batch.flatten :: workers, done⟩
  | publish (h : Nat) (q left right : List Job) (id : Nat) (child keep done : Job)
      (space : q.length < 64) :
      Step ⟨h, q, left ++ (id :: (child ++ keep)) :: right, done⟩
        ⟨h, q ++ [child], left ++ keep :: right, id :: done⟩
  | localStep (h : Nat) (q left right : List Job) (id : Nat) (keep done : Job) :
      Step ⟨h, q, left ++ (id :: keep) :: right, done⟩
        ⟨h, q, left ++ keep :: right, id :: done⟩
  | finish (h : Nat) (q left right : List Job) (done : Job) :
      Step ⟨h, q, left ++ [] :: right, done⟩ ⟨h, q, left ++ right, done⟩

theorem distinct (h i n : Nat) (space : n < 64) (live : i < n) :
    (h + n) % 64 ≠ (h + i) % 64 := by omega

theorem shift (h k i : Nat) :
    ((h + k) % 64 + i) % 64 = (h + (k+i)) % 64 := by omega

theorem bounded {s t} (move : Step s t) (ok : Safe s) : Safe t := by
  cases move <;> simp [Safe] at * <;> omega

theorem account {s t} (move : Step s t) (id : Nat) : total t id = total s id := by
  cases move <;> simp [total, List.count_cons] <;> omega

theorem decreases {s t} (move : Step s t) : fuel t < fuel s := by
  cases move <;> simp [fuel] <;> omega

def closed (s : State) : Prop := s.ready = [] ∧ s.active = []

/-- An empty queue is insufficient for retirement. A live producer can
    still publish, even if every other worker is asleep. -/
theorem canPublish (h id : Nat) (child keep done : Job) :
    Step ⟨h, [], [id :: (child ++ keep)], done⟩ ⟨h, [child], [keep], id :: done⟩ :=
  .publish h [] [] [] id child keep done (by decide)

theorem quiescent {s t} (stop : closed s) (move : Step s t) : False := by
  cases move <;> simp_all [closed]

/-- Every unfinished state has an available step, including a full ring.
    This is progress of the abstract machine, assuming threads run and
    filesystem calls return. -/
theorem progress (s : State) (live : ¬ closed s) : ∃ t, Step s t := by
  rcases s with ⟨h,q,workers,done⟩
  cases workers with
  | nil =>
    cases q with
    | nil => exact False.elim (live ⟨rfl,rfl⟩)
    | cons a rest => exact ⟨_, .take h [a] rest [] done (by simp) (by decide)⟩
  | cons a rest =>
    cases a with
    | nil => exact ⟨_, .finish h q [] rest done⟩
    | cons id keep => exact ⟨_, .localStep h q [] rest id keep done⟩

inductive Run : State → State → Prop
  | refl (s : State) : Run s s
  | next {s t u} : Step s t → Run t u → Run s u

/-- In every completed execution each initial token has precisely its
    original multiplicity, regardless of batch size and interleaving. -/
theorem complete {s t} (run : Run s t) (stop : closed t) (id : Nat) :
    t.done.count id = total s id := by
  induction run with
  | refl => simp [total, stop.1, stop.2]
  | next move _ ih => exact (ih stop).trans (account move id)

end CLean.WorkQueue
