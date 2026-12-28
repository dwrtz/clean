namespace SQLite.Profile
set_option maxRecDepth 32768

/-- The loop template corresponds to Scan. The platform implementation
    of cl_load is separately pinned by the project. -/
def loopText : String := r##"/* Input is an exact byte span. No padding or UTF-8 validity required. */
#include "lanes.h"
#include "Tail/checked.c"

static int clean_length(const unsigned char *z, int n) {
    uint64_t carry = 0;
    unsigned total = 0;
    CL_HINT
    while (n >= CL_WIDTH) {
        struct cl_masks m = cl_load(z);
        if (m.nul) break;
        uint64_t skip = cl_skip(m.high, m.cont, carry);
        carry = m.high >> (CL_WIDTH - 1);
        total += CL_WIDTH - __builtin_popcountll(skip);
        z += CL_WIDTH;
        n -= CL_WIDTH;
    }
#if CL_WIDTH == 64
    if (n > 0 && n < 64) {
        uint64_t live = (1ULL << n) - 1;
        struct cl_masks m = cl_load_tail(z, live);
        if (!m.nul) {
            uint64_t skip = cl_skip(m.high, m.cont, carry);
            total += n - __builtin_popcountll(skip);
            return (int)total;
        }
    }
#endif
    while (n > 0 && *z) {
        total += (unsigned)cl_step(carry, *z);
        carry = *z >> 7;
        ++z;
        --n;
    }
    return (int)total;
}
"##

def prologue : String := r##"static void lengthFunc(
  sqlite3_context *context,
  int argc,
  sqlite3_value **argv
){
  assert( argc==1 );
  UNUSED_PARAMETER(argc);
  switch( sqlite3_value_type(argv[0]) ){
    case SQLITE_BLOB:
    case SQLITE_INTEGER:
    case SQLITE_FLOAT: {
      sqlite3_result_int(context, sqlite3_value_bytes(argv[0]));
      break;
    }
    case SQLITE_TEXT: {
      const unsigned char *z = sqlite3_value_text(argv[0]);
      const unsigned char *z0;
      if( z==0 ) return;
"##
def epilogue : String := r##"      z0 = z;
      while( 1 /*exit-by-break*/ ){
                      /*  vvvvvv----  See tag-20260418-01 */
        if( (u8)(z[0]-1)<(0x80-1) ){
          z++;
        }else if( z[0]==0 ){
          break;
        }else{
          z++;
          while( (z[0]&0xc0)==0x80 ){ z++; z0++; }
        }
      }
      sqlite3_result_int(context, (int)(z-z0));
      break;
    }
    default: {
      sqlite3_result_null(context);
      break;
    }
  }
}
"##
def fastPath : String := r##"      /* After successful UTF-8 conversion, n excludes the trailing NUL. */
      if( argv[0]->n>=16 ){
        sqlite3_result_int(context, clean_length(z,argv[0]->n));
        break;
      }
"##

theorem sourceMatch :
    original = prologue ++ epilogue ∧
    replacement = prologue ++ fastPath ++ epilogue ∧
    kernel = loopText := by exact ⟨rfl,rfl,rfl⟩

/-- The small-input path retains the upstream loop verbatim. -/
def dispatch (width : Nat) (xs : List UInt8) :=
  if xs.length ≥ 16 then Scan.run width xs else Length.upstream xs

theorem dispatchCorrect (width : Nat) (xs : List UInt8) (pos : 0 < width)
    (fits : width ≤ 64) (small : xs.length < 2^31) :
    dispatch width xs = Length.upstream xs ∧
    (Int32.ofNat (dispatch width xs)).toInt = (Length.upstream xs : Int) := by
  have eq : dispatch width xs = Length.upstream xs := by
    simp [dispatch, Scan.correct width xs pos fits]
  have bound := Length.bound false xs
  rw [eq, Length.equivalent]
  exact ⟨rfl, Int32.toInt_ofNat_of_lt (by omega)⟩

structure Candidate where
  width : Nat
  unroll : Nat
  header : String

def render (w u : Nat) : String :=
  "#define CL_WIDTH " ++ toString w ++ "\n#define CL_HINT _Pragma(\"GCC unroll " ++
  toString u ++ "\")\n#include \"kernel.h\"\n#undef CL_HINT\n#undef CL_WIDTH\n"

def space : List Candidate := [
  ⟨16,1,v16u1⟩,
  ⟨16,2,v16u2⟩,
  ⟨16,4,v16u4⟩,
  ⟨16,8,v16u8⟩,
  ⟨32,1,v32u1⟩,
  ⟨32,2,v32u2⟩,
  ⟨32,4,v32u4⟩,
  ⟨32,8,v32u8⟩,
  ⟨64,1,v64u1⟩,
  ⟨64,2,v64u2⟩,
  ⟨64,4,v64u4⟩,
  ⟨64,8,v64u8⟩]

def matchesProfile (c : Candidate) : Bool :=
  [16,32,64].contains c.width && [1,2,4,8].contains c.unroll &&
  c.header == render c.width c.unroll

theorem eligible : space.all matchesProfile = true := by decide +kernel

/-- Choosing by runtime cannot change these obligations. The unroll
    directive is a compiler hint with no effect on the C abstract loop. -/
theorem selection (c : Candidate) (chosen : c ∈ space)
    (xs : List UInt8) (small : xs.length < 2^31) :
    c.header = render c.width c.unroll ∧
    dispatch c.width xs = Length.upstream xs ∧
    (∀ a ∈ (Scan.scan c.width 0 0 false xs).loads, Scan.Safe xs.length a) ∧
    (Int32.ofNat (dispatch c.width xs)).toInt = (Length.upstream xs : Int) := by
  have h := List.all_eq_true.mp eligible c chosen
  simp [matchesProfile] at h
  have pos : 0 < c.width := by omega
  have fits : c.width ≤ 64 := by omega
  have safe := Scan.bounds c.width xs pos fits small
  have checked := dispatchCorrect c.width xs pos fits small
  exact ⟨h.2, checked.1, safe.1, checked.2⟩

end SQLite.Profile
