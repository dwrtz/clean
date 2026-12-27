-- Compare counts directly with the hooked implementation. The test uses
-- disjoint home slots and recomputes occupancy independently from keys.
open Inc
def trace (cfg : Mode) : IO Unit := do
  for r in [:9] do
    let width := 2 ^ r
    let mut cap := 0
    for u in [:1024] do
      for j in [:3] do
        let fresh := j == 0
        let count := if fresh then u else u+1
        let index := if j == 1 then 1 else u+1
        let q := unitSize cap
        let first := cap == 0
        let last := fresh && count == 4*q-1
        let next := if first then 15 else 2*cap+1
        let alloc := if first || (fresh && count == beginInit cfg q) then next else 0
        let clear := if first then 15 else if fresh then initWork cfg q count next else 0
        let scans := if first || !fresh then 0 else scanWork cfg q count cap
        let a := copyStart cfg q count
        let slots := if last then u else u+1
        let mut copied := 0
        if scans > 0 then
          for x in [1:slots+1] do
            let i := x*width % cap
            if a ≤ i && i < a+scans then copied := copied + 1
        let paired := if !first && !last && beginCopy cfg q ≤ count && index*width%cap < a then 1 else 0
        let pub := if first || last then 1 else 0
        IO.println s!"{width} {u} {j} {alloc} {clear} {scans} {copied} {paired} {pub}"
        if pub == 1 then cap := next

def main : IO Unit := do
  for cfg in [Mode.standard, .fast, .smooth] do
    trace cfg
