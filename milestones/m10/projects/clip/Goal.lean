namespace Project.Clip
open CL FJ F_clip_chunk

def slice (b : Buf) (base len : Nat) : Buf := ⟨len, fun i => b.data (base+i)⟩

def part (a : Args) (d : Layout) (j : Nat) : Args :=
  ⟨slice a.p_src (d.lo j) (d.len j),slice a.p_dst (d.lo j) (d.len j),d.len j,a.p_ceiling⟩

-- The actual condition and loop step generated from the C worker are used
-- by every lane. The last lane runs synchronously on the calling thread.
def parallel (a : Args) (d : Layout) : Kernel where
  S := State
  d := d
  dst := a.p_dst
  seed := fun j => init (part a d j)
  cursor := State.v_i
  out := fun s => s.a.p_dst
  result := State.v_count
  guard := cond1
  step := step1
  inv := fun j => inv (part a d j)
  value := fun i => min (a.p_src.data i) a.p_ceiling
  prefixSum := hits a.p_src.data a.p_ceiling

def correctOutput (a : Args) (dst : Buf) (answer : Nat) : Prop :=
  dst.size = a.p_n ∧ (∀ i, i < a.p_n → dst.data i = min (a.p_src.data i) a.p_ceiling) ∧
  answer = hits a.p_src.data a.p_ceiling a.p_n

def layout (n asked : Nat) (alloc : Bool) (permit : Nat → Bool) (hn : 0 < n) : Layout :=
  ⟨n,width n asked,plan n asked alloc permit,width_le _ _,plan_lt _ _ _ hn⟩

-- Includes all permitted interleavings, an actual terminating witness and a
-- direct relation to the result of one complete call of the extracted worker.
def ParallelPost (a : Args) (d : Layout) (mem : Bool) : Prop :=
  let k := parallel a d
  k.Laws ∧
  (∀ j, j ≤ d.s → valid (part a d j) ∧ pre (part a d j) ∧
    ∃ t r, body (d.len j + 1) (init (part a d j)) = some (t,some r) ∧
      post (part a d j) t.a r) ∧
  (∃ h u, k.History mem h u a.p_n ∧ h.closed = true) ∧
  ∀ h u r, k.History mem h u r →
    Safe d.s mem h ∧ k.coherent u ∧ k.remaining u + r = a.p_n ∧
    k.spent h r ≤ a.p_n + 3*d.s + 2 ∧
    (h.closed = false → ∃ t v l, k.Event mem h u r t v l) ∧
    (∀ j, j < h.launched → h.done j = false → h.allocated mem = true ∧ h.joined ≤ j ∧ j < d.s) ∧
    (h.done d.s = true → k.total u h.joined =
      k.prefixSum d.n - k.prefixSum (d.lo d.s) + k.prefixSum (d.lo h.joined) ∧
      k.total u h.joined ≤ d.n) ∧
    (h.closed = true →
      r = a.p_n ∧ h.joined = d.s ∧ h.allocated mem = false ∧
      correctOutput a u.memory (k.total u d.s) ∧
      (∀ j, j ≤ d.s → k.total u j ≤ a.p_n) ∧
      ∃ t, body (a.p_n+1) (init a) = some (t,some (k.total u d.s)) ∧
        ∀ x, x < a.p_n → t.a.p_dst.data x = u.memory.data x)

def Certificate : Prop :=
  ∀ (a : Args) (asked : Nat) (alloc : Bool) (permit : Nat → Bool),
    valid a → pre a → asked ≤ maxWord →
    if hn : 0 < a.p_n then
      ParallelPost a (layout a.p_n asked alloc permit hn) (hasJobs a.p_n asked alloc)
    else
      plan a.p_n asked alloc permit = 0 ∧ hasJobs a.p_n asked alloc = false ∧
      correctOutput a a.p_dst 0 ∧ ∃ t, body 1 (init a) = some (t,some 0) ∧ post a t.a 0
end Project.Clip
