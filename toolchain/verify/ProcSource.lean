import Proc

namespace CLean.Proc

def Expr.valid (fields spans : List String) : Expr → Bool
  | .lit n => decide (n < 2^64)
  | .field x => fields.contains x
  | .get x e => spans.contains x && e.valid fields spans
  | .bin op a b => !op.test && a.valid fields spans && b.valid fields spans

def Guard.valid (fields spans : List String) (g : Guard) :=
  g.op.test && g.a.valid fields spans && g.b.valid fields spans

def Stmt.valid (fields spans prior : List String) : Stmt → Bool
  | .skip => true
  | .seq a b => a.valid fields spans prior && b.valid fields spans prior
  | .assign x e => fields.contains x && e.valid fields spans
  | .store x i e => spans.contains x && i.valid fields spans && e.valid fields spans
  | .branch g a b => g.valid fields spans && a.valid fields spans prior && b.valid fields spans prior
  | .loop g b => g.valid fields spans && b.valid fields spans prior
  | .call name => prior.contains name

private def ident (s : String) :=
  s.toList.head?.any (fun c => decide ('a' ≤ c ∧ c ≤ 'z')) && s.toList.all follows &&
    decide (s.length ≤ 63) && !reservedParam s

private def ordered (p : Program) (prior : List String) : List Function → Bool
  | [] => true
  | f :: fs =>
    ident f.name && "cl_".toList.isPrefixOf f.name.toList && decide (f.name.length > 3) && f.name != "cl_state" && !prior.contains f.name &&
    f.body.valid p.fields p.spans prior && ordered p (f.name :: prior) fs

def Program.valid (p : Program) :=
  let ids := p.fields ++ p.spans
  !ids.isEmpty && ids.all ident && decide (ids.Nodup ∧ ids.length ≤ 64) &&
    !p.functions.isEmpty && decide (p.functions.length ≤ 32) && ordered p [] p.functions

def Expr.render : Expr → String
  | .lit n => toString n ++ "ULL"
  | .field x => "s->" ++ x
  | .get x e => "s->" ++ x ++ "[" ++ e.render ++ "]"
  | .bin op a b => "(" ++ a.render ++ " " ++ op.c ++ " " ++ b.render ++ ")"

def Guard.render (g : Guard) := g.a.render ++ " " ++ g.op.c ++ " " ++ g.b.render

def Stmt.render (indent : String) : Stmt → String
  | .skip => ""
  | .seq a b => a.render indent ++ b.render indent
  | .assign x e => indent ++ "s->" ++ x ++ " = " ++ e.render ++ ";\n"
  | .store x i e => indent ++ "s->" ++ x ++ "[" ++ i.render ++ "] = " ++ e.render ++ ";\n"
  | .call name => indent ++ name ++ "(s);\n"
  | .branch g a b =>
    indent ++ "if (" ++ g.render ++ ") {\n" ++ a.render (indent ++ "    ") ++
    indent ++ "} else {\n" ++ b.render (indent ++ "    ") ++ indent ++ "}\n"
  | .loop g b =>
    indent ++ "while (" ++ g.render ++ ") {\n" ++ b.render (indent ++ "    ") ++ indent ++ "}\n"

def Program.render (p : Program) :=
  header ++ "\nstruct cl_state {\n" ++
  String.join (p.fields.map fun x => "    uint64_t " ++ x ++ ";\n") ++
  String.join (p.spans.map fun x => "    uint64_t *" ++ x ++ ";\n") ++ "};\n" ++
  String.join (p.functions.map fun f =>
    "\nstatic inline void " ++ f.name ++ "(struct cl_state *s) {\n" ++ f.body.render "    " ++ "}\n")

/-- Keep identifiers and numeric suffixes together and require multi-byte
    operators to be contiguous, including the member access arrow. -/
private def part (c : Char) := follows c || c == 'U' || c == 'L'

private def scan : Nat → List Char → List (List Char)
  | 0, cs => [cs]
  | _+1, [] => []
  | n+1, '-' :: '>' :: cs => ['-','>'] :: scan n cs
  | n+1, '=' :: '=' :: cs => ['=','='] :: scan n cs
  | n+1, '!' :: '=' :: cs => ['!','='] :: scan n cs
  | n+1, '<' :: '=' :: cs => ['<','='] :: scan n cs
  | n+1, '>' :: '=' :: cs => ['>','='] :: scan n cs
  | n+1, c :: cs =>
    if blank c then scan n cs
    else if part c then (c :: cs.takeWhile part) :: scan n (cs.dropWhile part)
    else [c] :: scan n cs

def tokens (s : String) := scan (s.length + 1) (s.toList.drop header.length)

structure Certified (src emitted : String) (p : Program) : Prop where
  exactHeader : header.toList.isPrefixOf src.toList = true
  replay : tokens src = tokens emitted
  output : emitted = p.render
  wellFormed : p.valid = true

end CLean.Proc
