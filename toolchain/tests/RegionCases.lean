import Region

open CLean.Region

private def base : Block Nat := ⟨7, 1, #[0,0,0,0,0,0], []⟩
private def whole : Handle := ⟨7, 1, 0, 6⟩
private def parts : Block Nat := {base with cuts := [2]}
private def front : Handle := {whole with hi := 2}
private def back : Handle := {whole with lo := 2}

private theorem cut : splitAt base whole 2 = some (parts,front,back) := by decide
example : join parts front back = some (base,whole) := rejoin cut
example : ¬owns parts whole := (split_valid cut).2.2.2.1
example : disjoint front back := (split_valid cut).2.2.1
example : (UInt64.ofNat back.lo + UInt64.ofNat 3).toNat = back.lo + 3 ∧
    back.lo + 3 < parts.cells.size :=
  index64 (s := back) (i := 3) (by decide) (by decide)

#guard allocate (empty 7) 6 0 = some (base,whole)
#guard (allocate (empty 7) 0 0).isNone
#guard (allocate base 6 1).isNone
#guard (splitAt base whole 0).isNone
#guard (splitAt base whole 6).isNone
#guard (splitAt base whole 7).isNone
#guard (splitAt parts whole 3).isNone
#guard (join parts back front).isNone
#guard (join parts front front).isNone
#guard (free parts front).isNone
#guard (free parts whole).isNone
#guard (read parts whole 1).isNone
#guard (read parts front 2).isNone
#guard (write parts back 4 9).isNone
#guard (write parts back (2^64-1) 9).isNone
#guard (read parts {front with slot := 8} 0).isNone
#guard (read parts {back with hi := 7} 1).isNone
#guard (read parts {back with lo := 3} 1).isNone

private def changed : Block Nat := {parts with cells := #[0,0,0,0,0,99]}
private theorem store : write parts back 3 99 = some changed := by decide
example : read changed back 3 = some 99 := read_after_write store
example (k : Nat) : read changed front k = read parts front k :=
  other_owner store (by decide) (by decide) k

private def vacantBlock : Block Nat := ⟨7, 1, #[], []⟩
private def fresh : Block Nat := {base with generation := 2}
private def newRoot : Handle := {whole with generation := 2}
private theorem release : free base whole = some vacantBlock := by decide
private theorem again : allocate vacantBlock 6 0 = some (fresh,newRoot) := by decide

example : free vacantBlock whole = none := no_double_free release whole
example (k v : Nat) :
    read fresh front k = none ∧ write fresh front k v = none ∧ free fresh front = none :=
  never_revives release (.alloc again) (by decide) k v

-- Same slot, size, offset and contents. Only the generation differs.
#guard (read fresh whole 0).isNone
#guard (write fresh whole 0 8).isNone
#guard (free fresh whole).isNone
#guard read fresh newRoot 0 = some 0

-- Nested partitions of generic data. Rejoin in a different order.
private def edit : Option (Array String) := do
  let (a, all) ← allocate (empty 9) 5 "x"
  let (b, l, r) ← splitAt a all 2
  let (c, mid, last) ← splitAt b r 1
  let d ← write c l 0 "first"
  let e ← write d mid 0 "middle"
  let f ← write e last 1 "last"
  let (g, prefixSpan) ← join f l mid
  let (h, root) ← join g prefixSpan last
  let _ ← free h root
  pure h.cells

#guard edit = some #["first", "x", "middle", "x", "last"]
