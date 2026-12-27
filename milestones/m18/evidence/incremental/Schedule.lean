namespace Inc

-- Extracted from the typed private-build loops and the mirrored-write
-- test. Bounds are exclusive. 'used' counts committed keys before this put.
def unitSize (cap : Nat) := (cap+1)/8
def initStart (q used : Nat) := (used-2*q)*16
def copyStart (q used : Nat) := (used-3*q)*8
def initEnd (q used cap : Nat) := min (initStart q used + 16) cap
def copyEnd (q used cap : Nat) := min (copyStart q used + 8) cap
def mirror (index q used : Nat) : Prop := 3*q ≤ used ∧ index < copyStart q used

end Inc
