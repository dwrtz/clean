import Validate

open CLean

def ex : List Tok := [.id "x", .op .sub, .id "y", .op .sub, .id "m", .op .mul, .lit 32]
def result : Expr := .bin .sub (.bin .sub (.arg 0) (.arg 1)) (.bin .mul (.arg 2) (.lit 32))
example : parseExpr ["x", "y", "m"] ex = some result := by rfl
example : Parsed ["x", "y", "m"] ex result :=
  parseExpr_sound (by rfl)
#guard (parseExpr [] [.lit (2^64)]).isNone
#guard (parseExpr [] [.lit (2^64-1)]).isSome
#guard (parseExpr [] [.lit 1, .q, .lit 2, .colon, .lit 3]).isNone
#guard (parseExpr [] [.lit 1, .op .ge, .lit 1]).isNone
#guard (parseExpr [] [.id "x"]).isNone
#guard (parseExpr [] [.lit 1,.semi]).isNone
#guard (parseExpr [] [.lit 1,.lit 1]).isNone
#guard (parseExpr [] [.lp,.lit 1,.rp,.op .sub,.lit 2]).isSome
#guard (parseExpr [] [.lit 1,.op .le,.lit 2,.op .gt,.lit 3,.q,.lit 1,.colon,.lit 2]).isNone
#guard (parseExpr [] ((List.replicate 64 .lp) ++ [.lit 42] ++ (List.replicate 64 .rp))).isSome
#guard (parseExpr [] (List.flatten (List.replicate 255 [.lit 1,.op .add]) ++ [.lit 2])).isSome

def prog (n : String) (ps : List String) (e : List Tok) : List Tok :=
  [.id "uint64_t", .id n, .lp] ++
  List.intercalate [.comma] (ps.map fun p => [.id "uint64_t", .id p]) ++
  [.rp, .lb, .id "return"] ++ e ++ [.semi,.rb]
def minFn := prog "cl_min" ["x","y"] [.id "x",.op .le,.id "y",.q,.id "x",.colon,.id "y"]
def identFn := prog "cl_ident" ["x"] [.id "x"]
def exampleFs : List Fn :=
  [⟨"cl_min", ["x","y"], .ite (.bin .le (.arg 0) (.arg 1)) (.arg 0) (.arg 1)⟩,
   ⟨"cl_ident", ["x"], .arg 0⟩]
example : ParsedProgram (minFn ++ identFn) exampleFs := parseProgram_sound (by rfl)
example : unitOK exampleFs = true := ParsedProgram.unitOK (ts:=minFn ++ identFn) (parseProgram_sound (by rfl))
#guard (parseProgram []).isNone
#guard (parseProgram (minFn ++ [.rb])).isNone
#guard (parseProgram (minFn ++ minFn)).isNone
#guard (parseProgram (prog "cl_n" ["x","x"] [.id "x"])).isNone
#guard (parseProgram (prog "cl_n" ["x","return"] [.id "x"])).isNone
#guard (parseProgram (prog "cl_n" ["uint64_t"] [.lit 1])).isNone
#guard (parseProgram (prog "cl_n" ["__arg"] [.id "__arg"])).isNone
#guard (parseProgram (prog "cl_n" ["x","a"] [.id "y"])).isNone
#guard (parseProgram (prog "cl_n" [] [.lit 1])).isNone
#guard (parseProgram (prog "cl_n" ["x"] [])).isNone
#guard (parseProgram (prog "notcl_n" ["x"] [.id "x"])).isNone
#guard (parseProgram (prog "cl_n" ((List.range 17).map (fun i => "x" ++ toString i)) [.lit 5])).isNone
#guard (parseProgram (prog "cl_n" ((List.range 16).map (fun i => "x" ++ toString i)) [.lit 5])).isSome
def gen (n : Nat) := (List.range n).flatMap (fun i => prog ("cl_f" ++ toString i) ["x"] [.id "x"])
#guard (parseProgram (gen 128)).isSome
#guard (parseProgram (gen 129)).isNone

-- Check spellings independently of the C frontend's early rejections.
def scanBody (s : String) := (lex (header ++ s)).map Subtype.val
#guard scanBody " x\t<= 18446744073709551615ULL\n" == some [.id "x", .op .le, .lit (2^64-1)]
#guard (lex " #include <stdint.h>\n").isNone
#guard (scanBody "18446744073709551616ULL").isNone
#guard (scanBody "010ULL").isNone
#guard (scanBody "5ULLfoo").isNone
#guard (scanBody "5UL").isNone
#guard (scanBody "a++b").isNone
#guard (scanBody "a&&b").isNone
#guard (scanBody "a!=b") == some [.id "a", .op .ne, .id "b"]
#guard (scanBody (String.mk (List.replicate 64 'x'))).isNone
