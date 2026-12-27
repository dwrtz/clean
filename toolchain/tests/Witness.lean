-- Replay a proposed ordering of timestamps from an actual call batch.
-- Native observations are supplied as data via stdin, never Lean source.
namespace CM.Witness

-- The retained production histories have no injected allocation failures.
-- Reject a failed nonzero write even though the general Spec allows it.
def oracle (m : View) : Op → Reply × View
  | .get k old => match m k with
    | some v => (.get true v, m)
    | none => (.get false old, m)
  | .put k v => if k = 0 then (.put false, m)
    else (.put true, fun x => if x = k then some v else m x)

theorem sound (m : View) (op : Op) :
    Spec m op (oracle m op).1 (oracle m op).2 := by
  cases op with
  | get k old =>
    cases h : m k with
    | none => simp only [oracle,h]; exact .miss h
    | some v => simp only [oracle,h]; exact .hit h
  | put k v =>
    by_cases h : k = 0
    · simp only [oracle,if_pos h]; exact .failed
    · simp only [oracle,if_neg h]; exact .write h

abbrev Log := List (Op × Reply)

def play (m : View) : Log → Option View
  | [] => some m
  | (op,r)::rest =>
    if r = (oracle m op).1 then play (oracle m op).2 rest else none

theorem serial {m t : View} {prior rest : Log} (before : Serial prior m)
    (accepted : play m rest = some t) : Serial (prior ++ rest) t := by
  induction rest generalizing m prior with
  | nil => simp [play] at accepted; subst t; simpa using before
  | cons hd tl ih =>
    obtain ⟨op,r⟩ := hd
    rw [play] at accepted
    split at accepted
    next eq =>
      subst r
      simpa using ih (Serial.next before (sound m op)) accepted
    next => contradiction

structure Row where
  start : Nat
  stop : Nat
  call : Op × Reply

-- In the proposed order every earlier operation must start before every
-- later operation returns. Overlapping intervals can be taken either way.
def check (setup : Log) (rows : List Row) (ids : List Nat) : Option View :=
  if ids.Perm (List.range rows.length) then
    match ids.mapM (fun i => rows[i]?) with
    | none => none
    | some chosen =>
      if chosen.Pairwise (fun x y => x.start < y.stop) then
        play (fun _ => none) (setup ++ chosen.map Row.call)
      else none
  else none

theorem certified {setup : Log} {rows : List Row} {ids : List Nat} {t : View}
    (accepted : check setup rows ids = some t) :
    ids.Perm (List.range rows.length) ∧
    ∃ chosen : List Row, ids.mapM (fun i => rows[i]?) = some chosen ∧
      chosen.Pairwise (fun x y => x.start < y.stop) ∧
      Serial (setup ++ chosen.map Row.call) t := by
  unfold check at accepted
  split at accepted
  next perm =>
    split at accepted
    next => contradiction
    next chosen picked =>
      split at accepted
      next order =>
        exact ⟨perm,chosen,picked,order,by simpa using serial Serial.empty accepted⟩
      next => contradiction
  next => contradiction

def decode (input : Array Nat) (i : Nat) : Option Row := do
  let j := 2 + 7*i
  let a ← input[j]?
  let b ← input[j+1]?
  let write ← input[j+2]?
  let k ← input[j+3]?
  let v ← input[j+4]?
  let ok ← input[j+5]?
  let out ← input[j+6]?
  guard (a < b ∧ write ≤ 1 ∧ ok ≤ 1)
  guard (k ≤ CL.maxWord ∧ v ≤ CL.maxWord ∧ out ≤ CL.maxWord)
  if write == 1 then
    guard (out == v)
    return ⟨a,b,.put k v,.put (ok == 1)⟩
  return ⟨a,b,.get k v,.get (ok == 1) out⟩

-- stress.c uses three workers with three calls each, followed by three
-- quiescent reads. Odd-numbered batches preload seven keys per shard.
def validate (input : Array Nat) : Option View := do
  guard (input.size == 98)
  let seed ← input[0]?
  let width ← input[1]?
  guard (seed < 128 ∧ width = 2 ^ (seed % 4))
  let rows ← (List.range 12).mapM (decode input)
  guard ((rows.flatMap (fun x => [x.start,x.stop])).Perm (List.range 24))
  let setup : Log := (List.range (7*width*(seed%2))).map (fun i => (.put (1000+i) i,.put true))
  check setup rows (input.extract 86).toList

end CM.Witness

#print axioms CM.Witness.sound
#print axioms CM.Witness.serial
#print axioms CM.Witness.certified

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let result := do
      let fields ← (line.trim.splitOn " ").mapM String.toNat?
      CM.Witness.validate fields.toArray
    IO.println (if result.isSome then "MATCH" else "REJECT")
