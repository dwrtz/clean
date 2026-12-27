import Core
open RingProof

def readInts (line : String) : List Nat :=
  (line.trim.splitOn " ").map (fun w => w.toNat!)

def payload (n seed : Nat) : List Word :=
  (List.range n).map (fun i => ⟨(seed+17*i)%4294967296, Nat.mod_lt _ (by decide)⟩)

def main : IO Unit := do
  let input ← IO.getStdin
  let [m,b,k] := readInts (← input.getLine) | throw (IO.userError "code")
  let program := Code.mk (m == 1) (b == 1) k true
  let mut ring := blank 0
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let [fn,a,z,g] := readInts row | throw (IO.userError "command")
    let op : Op := match fn with
      | 0 => .reserve a (g == 1)
      | 1 => .write (payload a z) (g == 1)
      | 2 => .read a
      | 3 => .append a z (g == 1)
      | _ => .destroy
    let some reply := execute program ring op | throw (IO.userError "model fault")
    ring := reply.after
    let values : List Nat := [if reply.ok then 1 else 0,ring.head,ring.cap,ring.len,
                               ring.pool.issued,ring.pool.released,reply.out.length]
    let words := (reply.out ++ ring.xs).map Fin.val
    IO.println (String.intercalate " " ((values ++ words).map toString))
