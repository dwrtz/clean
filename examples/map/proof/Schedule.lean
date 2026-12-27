namespace Inc

-- The cases are CM_PROFILE 0, 1 and 2 in that order.
inductive Mode where
  | standard | fast | smooth
  deriving DecidableEq, Repr

def unitSize (cap : Nat) := (cap+1)/8
def initDiv : Mode → Nat
  | .standard => 4
  | .fast => 4
  | .smooth => 2
def copyDiv : Mode → Nat
  | .standard => 2
  | .fast => 4
  | .smooth => 2

def initStep (cfg : Mode) := 16 * initDiv cfg
def copyStep (cfg : Mode) := 8 * copyDiv cfg
def initSteps (cfg : Mode) (q : Nat) := (q + initDiv cfg - 1) / initDiv cfg
def copySteps (cfg : Mode) (q : Nat) := (q + copyDiv cfg - 1) / copyDiv cfg
def beginCopy (cfg : Mode) (q : Nat) := 4*q - copySteps cfg q
def beginInit (cfg : Mode) (q : Nat) := beginCopy cfg q - initSteps cfg q
def initStart (cfg : Mode) (q used : Nat) := (used - beginInit cfg q) * initStep cfg
def copyStart (cfg : Mode) (q used : Nat) := (used - beginCopy cfg q) * copyStep cfg
def initEnd (cfg : Mode) (q used cap : Nat) := min (initStart cfg q used + initStep cfg) cap
def copyEnd (cfg : Mode) (q used cap : Nat) := min (copyStart cfg q used + copyStep cfg) cap
def mirror (cfg : Mode) (index q used : Nat) : Prop :=
  beginCopy cfg q ≤ used ∧ index < copyStart cfg q used

end Inc
