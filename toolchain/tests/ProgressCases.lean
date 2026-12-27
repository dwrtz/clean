import Progress

open CLean.Progress

-- A loop may take exactly n iterations. Every attempted byte match in
-- the body succeeds as long as the input has enough bytes.
def trips (n : Nat) : Oracle := fun path => path.contains false || path.length < n
def always : Oracle := fun _ => true
def never : Oracle := fun _ => false
def pair : Stmt := .seq (.eat 1) (.eat 1)
def pairs : Stmt := .loop pair

#guard pair.minimum == 2
#guard pairs.safe
#guard !((Stmt.eat 0).safe)
#guard !((Stmt.loop .nop).safe)
#guard !((Stmt.loop (.alt (.eat 1) .nop)).safe)
#guard !((Stmt.loop (.loop (.eat 1))).safe)
#guard !((Stmt.loop .call).safe)
#guard (Stmt.loop (.seq .call (.eat 1))).safe

#guard run (trips 3) 7 .nop 0 pairs 1 == some 7
#guard run (trips 3) 6 .nop 0 pairs 1 == none
#guard run always 7 .nop 0 pairs 1 == none
#guard run never 7 .nop 0 pairs 7 == some 7
#guard run never 7 .nop 0 pairs 8 == none
#guard run always 3 .nop 0 (.eat 0) 0 == none
#guard run never 3 .nop 0 (.eat 1) 0 == none

-- Both branches begin at the same position. Arbitrary choices at deeper
-- calls are independent of the caller's tests.
def descend : Stmt := .alt (.seq (.eat 1) .call) (.eat 1)
def once : Oracle := fun path => path != [false, true]
#guard descend.safe
#guard descend.minimum == 1
#guard run once 2 descend 2 .call 0 == some 2
#guard run once 2 descend 1 .call 0 == none
#guard run once 1 descend 2 .call 0 == none
#guard run always 100 .call 65 .call 0 == none
#guard run always 1 (.eat 1) 0 .call 0 == none
#guard run always 1 (.eat 1) 1 .call 0 == some 1

-- Natural-number bounds preclude even the largest word-sized offset
-- from wrapping back to the beginning of the buffer.
#guard run always (2^64-1) .nop 0 (.eat 1) (2^64-2) == some (2^64-1)
#guard run always (2^64-1) .nop 0 (.eat 2) (2^64-2) == none

example {o : Oracle} {size pos last fuel : Nat} {expr : Stmt}
    (h : run o size expr fuel pairs pos = some last) :
    ∃ n, pos + 2*n ≤ last ∧ last ≤ size := by
  obtain ⟨n, steps, _⟩ := run_iterations (by decide) h
  have eq := prefix_bound (by decide) steps
  refine ⟨n, ?_, eq.2.1⟩
  rw [Nat.mul_comm]
  exact eq.1
