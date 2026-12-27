import Arena

open CLean.Arena

-- Conceptually uninitialized slots have arbitrary contents. An empty
-- arena cannot read them, regardless of what they happen to contain.
def leaf : Record := ⟨512, 11, 0, 0, 0, 0, 0⟩
def binary : Record := ⟨43, 0, 0, 2, 0, 1, 0⟩
def fresh : State 3 := ⟨0, fun _ => leaf⟩
def one : State 3 := (store fresh leaf).2
def two : State 3 := (store one {leaf with value := 12}).2
def three : State 3 := (store two binary).2

#guard get fresh 0 == none
#guard (store fresh binary).1 == 3
#guard (store one binary).1 == 3
#guard (store two binary).1 == 2
#guard (store three leaf).1 == 3
#guard (store three leaf).2.used == 3
#guard get three 2 == some binary
#guard get three 3 == none
#guard get (reset three) 2 == none
#guard (walk three 2 3).ok
#guard (walk three 2 3).events == [(2,0),(0,0),(2,1),(1,0),(2,2)]
#guard walk three 2 2 == failed

-- Accept a shared subtree. The phase after each child belongs to its
-- parent, including when two children have the same index.
def unary : Record := {leaf with arity := 1, x := 0, y := 99, z := 99}
def ternary : Record := {binary with arity := 3, z := 0}
def branch : State 3 := (store (store one unary).2 ternary).2
#guard walk branch 2 3 ==
  ⟨true, [(2,0),(0,0),(2,1),(1,0),(0,0),(1,1),(2,2),(0,0),(2,3)]⟩
#guard (store two {ternary with z := 2}).1 == 3
#guard (store one {unary with arity := 4}).1 == 3

-- Invalid counts and arities fail before the first callback. A cycle
-- detected in the second child must stop before the parent's final phase.
#guard walk {three with used := 4} 0 3 == failed
#guard walk (⟨1, fun _ => {leaf with arity := 4}⟩ : State 3) 0 3 == failed
def back : State 2 := ⟨2, fun j => if j.val = 1 then binary else leaf⟩
#guard walk back 1 2 == ⟨false, [(1,0),(0,0),(1,1)]⟩

-- The largest possible 32-bit arena still has an unambiguous sentinel.
def almostFull : State (2^32 - 1) := ⟨4294967294, fun _ => leaf⟩
def full := (store almostFull leaf).2
#guard (store almostFull leaf).1 == 4294967294
#guard full.used.toNat == 4294967295
#guard (store full leaf).1 == 4294967295
#guard (store full leaf).2.used == full.used
