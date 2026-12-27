open Dispatch

def tagNumber : Trigger → Nat
  | .invalid => 0
  | .idle => 1
  | .wait => 2
  | .full => 3
  | .age => 4
  | .drain => 5

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let s ← input.getLine
    if s.isEmpty then break
    let some [cap,age,ready,oldest,now,drain] := (s.trim.splitOn " ").mapM String.toNat?
      | throw (IO.userError "expected six words")
    let d := decidePoll ⟨cap,age⟩ ready oldest now (drain == 1)
    IO.println s!"{d.take} {d.delay} {tagNumber d.trigger}"
