import Cursor

open CLean.Cursor

-- The four input bytes are 'a', zero, 'b', 255. Tests use the explicit
-- byte count, including zero bytes and values above signed-char range.
private def sample : State :=
  ⟨4, 0, fun i => match i.val with | 0 => 97 | 1 => 0 | 2 => 98 | _ => 255⟩
private def moved (r : Bool × State) := (r.1, r.2.pos)
private def atEnd : State := { sample with pos := 4 }
private def huge : UInt64 := 18446744073709551615
private def corrupt : State := { sample with pos := huge }

#guard read sample 0 == some 97
#guard read sample 1 == some 0
#guard read sample 3 == some 255
#guard read sample 4 == some 0
#guard read atEnd 0 == some 0
#guard read corrupt 1 == some 0
#guard moved (advance sample 0) == (false, 0)
#guard moved (advance sample 4) == (true, 4)
#guard moved (advance sample 5) == (false, 0)
#guard moved (advance corrupt 1) == (false, huge)
#guard moved (advance atEnd huge) == (false, 4)

private def hits : Literal 3 := fun j => match j.val with | 0 => 97 | 1 => 0 | _ => 98
private def misses : Literal 3 := fun j => if j.val = 0 then 97 else 0

#guard (matchesAt sample 3 hits).map moved == some (true, 3)
#guard (matchesAt sample 3 misses).map moved == some (false, 0)
#guard (matchesAt {sample with pos := 2} 3 hits).map moved == some (false, 2)
#guard (matchesAt sample 0 (fun _ => 0)).map moved == some (false, 0)
#guard (matchesAt atEnd 1 (fun _ => 0)).map moved == some (false, 4)
#guard (matchesAt corrupt 1 (fun _ => 0)).map moved == some (false, huge)
#guard (matchesAt {sample with pos := 3} 1 (fun _ => 255)).map moved == some (true, 4)

-- An arbitrary enormous span can be modeled as a function of its index.
-- The last valid byte can be read, and its successor never wraps to zero.
private def last : State := ⟨huge, huge - 1, fun _ => 37⟩
#guard read last 0 == some 37
#guard read last 1 == some 0
#guard read last huge == some 0
#guard moved (advance last 1) == (true, huge)
#guard moved (advance last 2) == (false, huge - 1)
#guard (matchesAt last 1 (fun _ => 37)).map moved == some (true, huge)
#guard (matchesAt last huge (fun _ => 37)).map moved == some (false, huge - 1)
#guard loop { last with pos := 0 } huge (fun _ => 37) (huge - 1) == some true
