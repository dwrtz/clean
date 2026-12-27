open LF.Examples
def main : IO Unit := do
  for (k,a,b) in schedules do
    let .get ok word := answer k a b | throw (IO.userError "unexpected put")
    IO.println s!"{k} {a} {b} {if ok then 1 else 0} {word}"
