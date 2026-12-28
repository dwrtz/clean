namespace SQLite.Delivery
open SQLite.Profile

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def identified (c : Candidate) : Bool :=
  decision == "v" ++ toString c.width ++ "u" ++ toString c.unroll ++ "\n"

def winner : Candidate := (space.find? identified).getD ⟨0,0,""⟩

theorem admitted : winner ∈ space := by
  have found : space.find? identified = some winner := by rfl
  exact List.mem_of_find?_eq_some found

/-- Split the original source files at their include boundaries and
    reassemble the delivered function with internal-linkage helpers. -/
def closing := "#undef CL_HINT\n#undef CL_WIDTH\n"
def stdint := "#include <stdint.h>\n"
def generated := stdint ++ "static inline " ++ stepLine ++ "static inline " ++ skipLine

def assembled := switches ++ introLine ++ intrinsics ++ generated ++
  loopBody ++ closing ++ replacement

theorem expand :
    winner.header = switches ++ "#include \"kernel.h\"\n" ++ closing ∧
    kernel = introLine ++ "#include \"lanes.h\"\n#include \"Tail/checked.c\"\n" ++ loopBody ∧
    Tail.Translation.native = stdint ++ stepLine ++ skipLine ∧
    delivered = assembled := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem result (xs : List UInt8) (small : xs.length < 2^31) :
    delivered = assembled ∧
    winner.header = render winner.width winner.unroll ∧
    dispatch winner.width xs = Length.upstream xs ∧
    (∀ a ∈ (Scan.scan winner.width 0 0 false xs).loads, Scan.Safe xs.length a) ∧
    (Int32.ofNat (dispatch winner.width xs)).toInt = (Length.upstream xs : Int) :=
  ⟨expand.2.2.2, selection winner admitted xs small⟩

end SQLite.Delivery
