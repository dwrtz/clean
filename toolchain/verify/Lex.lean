import Syntax

namespace CLean

-- Source grammar for this profile. Only the exact stdint header is
-- admitted. The rest is ASCII and has no comments or macro expansion.
def header := "#include <stdint.h>\n"
def blank (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)
def initial (c : Char) : Bool := c == '_' || ('a' ≤ c && c ≤ 'z')
def follows (c : Char) : Bool := initial c || c.isDigit

def Tok.spell : Tok → String
  | .id s => s
  | .lit n => toString n ++ "ULL"
  | .op o => o.c
  | .lp => "(" | .rp => ")" | .q => "?" | .colon => ":"
  | .comma => "," | .lb => "{" | .rb => "}" | .semi => ";"

def boundary (rest : List Char) := !(rest.head?.any follows)
def Tok.valid (tail : List Char) : Tok → Bool
  | .id s => s.toList.head?.any initial && s.toList.all follows &&
             decide (s.length < 64) && boundary tail
  | .lit n => decide (n < 2^64) && boundary tail
  | .op .lt | .op .gt => tail.head? != some '='
  | .op .add => tail.head? != some '+'
  | .op .sub => tail.head? != some '-'
  | .op .band => tail.head? != some '&'
  | .op .bor => tail.head? != some '|'
  | _ => true

/-- Read left to right. The token accumulator is in reverse order.
    A step accounts for exactly one blank or the exact spelling of a token. -/
inductive Scanned (start : List Char) : List Char → List Tok → Prop where
  | beginScan : Scanned start start []
  | space {c rest rev} : Scanned start (c :: rest) rev →
      blank c = true → Scanned start rest rev
  | token {t : Tok} {rest rev} : Scanned start (t.spell.toList ++ rest) rev →
      t.valid rest = true → Scanned start rest (t :: rev)

def Lexed (src : String) (ts : List Tok) : Prop :=
  ∃ body, src.toList = header.toList ++ body ∧ Scanned body [] ts.reverse

private def candidate (c : Char) (cs : List Char) : Option Tok := do
  if initial c then return .id (String.mk (c :: cs.takeWhile follows))
  if c.isDigit then
    let digits := c :: cs.takeWhile Char.isDigit
    guard (digits.length ≤ 20)
    return .lit (digits.foldl (fun n d => n * 10 + (d.toNat - 48)) 0)
  match c, cs.head? with
  | '(', _ => some .lp | ')', _ => some .rp
  | '{', _ => some .lb | '}', _ => some .rb
  | '?', _ => some .q | ':', _ => some .colon
  | ',', _ => some .comma | ';', _ => some .semi
  | '=', some '=' => some (.op .eq) | '!', some '=' => some (.op .ne)
  | '<', some '=' => some (.op .le) | '>', some '=' => some (.op .ge)
  | '<', _ => some (.op .lt) | '>', _ => some (.op .gt)
  | '+', _ => some (.op .add) | '-', _ => some (.op .sub)
  | '*', _ => some (.op .mul) | '^', _ => some (.op .bxor)
  | '|', _ => some (.op .bor) | '&', _ => some (.op .band)
  | _, _ => none

private def consume : (s input : List Char) →
    Option { rest : List Char // input = s ++ rest }
  | [], xs => some ⟨xs, rfl⟩
  | _ :: _, [] => none
  | c :: s, d :: ds => do
    if h : c = d then
      let ⟨rest, eq⟩ ← consume s ds
      return ⟨rest, by simp [h, eq]⟩
    else none

private def scan {start : List Char} : Nat → (input : List Char) → (rev : List Tok) →
    Scanned start input rev → Option { ts : List Tok // Scanned start [] ts.reverse }
  | _, [], rev, h => some ⟨rev.reverse, by simpa using h⟩
  | 0, _ :: _, _, _ => none
  | fuel+1, c :: cs, rev, h => do
    if hb : blank c then scan fuel cs rev (.space h hb)
    else
      let t ← candidate c cs
      let ⟨rest, eq⟩ ← consume t.spell.toList (c :: cs)
      if ok : t.valid rest then
        scan fuel rest (t :: rev) (.token (eq ▸ h) ok)
      else none

def lex (src : String) : Option { ts : List Tok // Lexed src ts } := do
  let ⟨body, eq⟩ ← consume header.toList src.toList
  let ⟨ts, h⟩ ← scan (body.length + 1) body [] .beginScan
  return ⟨ts, body, eq, h⟩

end CLean
