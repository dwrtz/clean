import Validate

open CLean

/-- No AST code or declarations from the trace are executed. Only after the
    byte checks succeed do we write Lean syntax from the independent parse. -/
private def certificate (src tokens trace c defs : String) (fs : List Fn) : String := Id.run do
  let mut result := "import Validate\n" ++ defs ++
    "\nnamespace Translation\nset_option maxHeartbeats 32000000\nset_option maxRecDepth 16384\n\n" ++
    "def src := " ++ reprStr src ++ "\n" ++
    "def tokens := " ++ reprStr tokens ++ "\n" ++
    "def ast := " ++ reprStr trace ++ "\n" ++
    "def native := " ++ reprStr c ++ "\n" ++
    "def defs := " ++ reprStr defs ++ "\n" ++
    "def program : List CLean.Fn := " ++ ((repr fs).pretty 1000000).replace "\n" " " ++ "\n\n" ++
    "theorem verified : CLean.Accepted src tokens ast native defs program :=\n" ++
    "  CLean.validate_sound (by rfl)\n\n"
  for (f, i) in fs.zipIdx do
    let call := f.name ++ String.join ((List.range f.params.length).map fun j =>
      " (ρ " ++ toString j ++ ")")
    result := result ++ "theorem body" ++ toString i ++ " (ρ : Nat → UInt64) :\n    " ++
      call ++ " = program[" ++ toString i ++ "].body.eval ρ := by rfl\n"
  return result ++ "end Translation\n"

private def read (path : System.FilePath) : IO String := do
  let bytes ← IO.FS.readBinFile path
  let some s := String.fromUTF8? bytes | throw (IO.userError "non-UTF8 input")
  return s

def main (args : List String) : IO UInt32 := do
  let [dir] := args | throw (IO.userError "expected one build directory")
  let base := System.FilePath.mk dir
  let src ← read (base / "input.c")
  let tokens ← read (base / "tokens.trace")
  let ast ← read (base / "parse.trace")
  let c ← read (base / "checked.c")
  let defs ← read (base / "Definitions.lean")
  match validate src tokens ast c defs with
  | .error reason =>
    IO.eprintln ("translation rejected: " ++ reason)
    return 1
  | .ok fs =>
    IO.FS.writeFile (base / "Translation.lean") (certificate src tokens ast c defs fs)
    IO.FS.writeFile (base / "obligations.txt") (String.join (fs.map fun f => f.name ++ "_spec\n"))
    return 0
