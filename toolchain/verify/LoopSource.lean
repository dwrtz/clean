import Loop
import Program
import Lex

/-!
The C parser proposes data. Replay its spelling in Lean against both the
original header and the exact bytes released to the host compiler. No source
names, buffer layouts or copy sequences are fixed by this checker.
-/
namespace CLean.Loops
open Loop

inductive Elem where
  | f32 | u32 | u64 | byte
  deriving Repr, DecidableEq, BEq

structure Function where
  name : String
  ty : Elem
  count : String
  strideName : String
  index : String
  names : List String
  kernel : Kernel
  deriving Repr, DecidableEq, BEq

def Elem.c : Elem → String
  | .f32 => "float"
  | .u32 => "uint32_t"
  | .u64 => "uint64_t"
  | .byte => "unsigned char"

def ident (s : String) : Bool :=
  s.toList.head?.any initial && s.toList.all follows && decide (s.length < 64) &&
  !reservedParam s && s != "uint32_t"

def Function.valid (f : Function) : Bool :=
  let k := f.kernel
  let ids := [f.name, f.count, f.index] ++ f.names ++
    if f.strideName.isEmpty then [] else [f.strideName]
  "cl_".toList.isPrefixOf f.name.toList && ids.all ident && decide ids.Nodup &&
  f.names.length == k.spans.length && !f.names.isEmpty &&
  decide (f.names.length ≤ 16 ∧ k.body.length ≤ 16) &&
  (!f.strideName.isEmpty || (k.strideLimit == 1 && k.spans.all (·.step != .stride))) &&
  k.safe

def Function.factor (f : Function) : Factor → String
  | .fixed n => toString n
  | .stride => f.strideName

def Function.subscript (f : Function) (a : Access) : String :=
  let mul := match a.step with
    | .fixed 1 => ""
    | .fixed n => " * " ++ toString n ++ "u"
    | .stride => " * " ++ f.strideName
  let add := if a.lane = 0 then "" else " + " ++ toString a.lane ++ "u"
  f.names[a.buf]?.getD "" ++ "[" ++ f.index ++ mul ++ add ++ "]"

def Function.render (f : Function) : String :=
  let k := f.kernel
  let buffers := f.names.zip k.spans
  let stride := if f.strideName.isEmpty then "" else
    " stride " ++ f.strideName ++ " " ++ toString k.strideLimit ++ ";"
  let spans := buffers.map fun (name, b) =>
    "    span " ++ name ++ " " ++ f.factor b.step ++ " " ++ toString b.width ++ ";\n"
  let params := buffers.map fun (name, b) =>
    (if b.writable then "" else "const ") ++ f.ty.c ++ " *restrict " ++ name
  let args := params ++ ["unsigned " ++ f.count] ++
    if f.strideName.isEmpty then [] else ["unsigned " ++ f.strideName]
  let copies := k.body.map fun c =>
    "        " ++ f.subscript c.dst ++ " = " ++
      (c.src.map f.subscript).getD "0" ++ ";\n"
  "/*@ count " ++ f.count ++ " " ++ toString k.limit ++ ";" ++ stride ++ "\n" ++
    String.join spans ++ "*/\nstatic inline void " ++ f.name ++ "(" ++
    String.intercalate ", " args ++ ") {\n    for (unsigned " ++ f.index ++
    " = 0; " ++ f.index ++ " < " ++ f.count ++ "; ++" ++ f.index ++ ") {\n" ++
    String.join copies ++ "    }\n}\n"

def render (fs : List Function) : String :=
  header ++ "\n" ++ String.intercalate "\n" (fs.map Function.render)

/-- Preserve word boundaries and indivisible punctuation. In particular
    '+ +' cannot stand for '++', and annotation delimiters must be intact.
    All other nonblank characters survive as individual tokens. -/
private def wordsAux : Nat → List Char → List (List Char)
  | 0, cs => [cs]
  | _+1, [] => []
  | n+1, '/' :: '*' :: '@' :: cs => ['/', '*', '@'] :: wordsAux n cs
  | n+1, '*' :: '/' :: cs => ['*', '/'] :: wordsAux n cs
  | n+1, '+' :: '+' :: cs => ['+', '+'] :: wordsAux n cs
  | n+1, '+' :: '=' :: cs => ['+', '='] :: wordsAux n cs
  | n+1, '-' :: '=' :: cs => ['-', '='] :: wordsAux n cs
  | n+1, '*' :: '=' :: cs => ['*', '='] :: wordsAux n cs
  | n+1, c :: cs =>
    if blank c then wordsAux n cs
    else if follows c then
      (c :: cs.takeWhile follows) :: wordsAux n (cs.dropWhile follows)
    else [c] :: wordsAux n cs

def words (s : String) : List (List Char) :=
  wordsAux (s.length + 1) (s.toList.drop header.length)

def valid (fs : List Function) : Bool :=
  !fs.isEmpty && decide (fs.length ≤ 32 ∧ (fs.map Function.name).Nodup) &&
  fs.all Function.valid

structure Certified (src emitted : String) (fs : List Function) : Prop where
  exactHeader : header.toList.isPrefixOf src.toList = true
  replay : words src = words emitted
  output : emitted = render fs
  bounded : valid fs = true
  correct : ∀ f ∈ fs, Correct f.kernel

theorem certify {src emitted : String} {fs} (headOK : header.toList.isPrefixOf src.toList = true)
    (replay : words src = words emitted) (rendered : emitted = render fs)
    (ok : valid fs = true) : Certified src emitted fs := by
  refine ⟨headOK, replay, rendered, ok, ?_⟩
  intro f hf
  have all := (Bool.and_eq_true_iff.mp ok).2
  have good := List.all_eq_true.mp all f hf
  exact sound (Bool.and_eq_true_iff.mp good).2

end CLean.Loops
