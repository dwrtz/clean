namespace Inc

-- Extracted from the typed writer, slice loops and segment address calculations.
-- Bounds are exclusive. 'used' counts committed keys before this put.
def unitSize (cap : Nat) := (cap+1)/8
def span (q : Nat) := (q+3)/4
def beginInit (q : Nat) := 4*q - 2*span q
def beginCopy (q : Nat) := 4*q - span q
def initStart (q used : Nat) := (used - beginInit q)*64
def copyStart (q used : Nat) := (used - beginCopy q)*32
def initEnd (q used cap : Nat) := min (initStart q used + 64) cap
def copyEnd (q used cap : Nat) := min (copyStart q used + 32) cap
def mirror (index q used : Nat) : Prop := beginCopy q ≤ used ∧ index < copyStart q used
def block (i : Nat) := i / 1024
def offset (i : Nat) := i % 1024
def blocks (cap : Nat) := (cap + 1023) / 1024
def cells (cap start : Nat) := min 1024 (cap - start)

end Inc
