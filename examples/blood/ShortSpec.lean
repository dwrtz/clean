import Init

/- Owner's reference. No vector widths, masks, padding, or implementation
   choices. The two functions stand for initialized immutably borrowed spans.
   Values outside the spans may be arbitrary. -/
namespace CLean.Short

structure Input where
  text : Nat → UInt8
  n : Nat
  key : Nat → UInt8
  w : Nat

structure Allowed (x : Input) : Prop where
  length : x.n < 2^63
  width : 1 ≤ x.w ∧ x.w ≤ 4
  literal : ∀ j < x.w, x.key j ≠ 10 ∧ 0 < x.key j ∧ x.key j < 128

def occurs (x : Input) (i : Nat) : Bool :=
  decide (i + x.w ≤ x.n) && (List.range x.w).all (fun j => x.text (i+j) == x.key j)

/-- Visit every byte, so matches may overlap. LF closes one line, EOF
    closes the last line. A match cannot include LF. -/
def lines (x : Input) (i : Nat) (openHit : Bool) : Nat → Nat
  | 0 => openHit.toNat
  | k+1 =>
    if x.text i = 10 then openHit.toNat + lines x (i+1) false k
    else lines x (i+1) (openHit || occurs x i) k

def reference (x : Input) := lines x 0 false x.n

theorem inhabited : ∃ x, Allowed x :=
  ⟨⟨fun _ => 0,0,fun _ => 97,1⟩,by constructor <;> decide +kernel⟩

end CLean.Short
