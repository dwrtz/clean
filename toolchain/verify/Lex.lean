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

/-- Every consumed ASCII character gets a marker. A tag starts each
    nonblank span and dots mark the remaining characters of that span. -/
def Tok.tag : Tok → Char
  | .id _ => 'I' | .lit _ => 'L' | .op _ => 'O' | _ => 'P'

def marks (tag : Char) : Nat → List Char
  | 0 => []
  | n+1 => tag :: List.replicate n '.'

@[simp] theorem marks_length (tag : Char) (n : Nat) : (marks tag n).length = n := by
  cases n <;> simp [marks]

/-- Read left to right, accumulating both tokens and marks in reverse.
    A step accounts for exactly one blank or the exact spelling of a token. -/
inductive Scanned (start : List Char) : List Char → List Tok → List Char → Prop where
  | beginScan : Scanned start start [] []
  | space {c rest rev labels} : Scanned start (c :: rest) rev labels →
      blank c = true → Scanned start rest rev ('W' :: labels)
  | token {t : Tok} {rest rev labels} : Scanned start (t.spell.toList ++ rest) rev labels →
      t.valid rest = true → Scanned start rest (t :: rev)
        ((marks t.tag t.spell.length).reverse ++ labels)

theorem Scanned.coverage {start rest rev labels} (h : Scanned start rest rev labels) :
    labels.length + rest.length = start.length := by
  induction h with
  | beginScan => simp
  | space _ _ ih => simp at ih ⊢; omega
  | token _ _ ih => simp [String.length] at ih ⊢; omega

def Marked (src : String) (ts : List Tok) (labels : String) : Prop :=
  ∃ body rev, src.toList = header.toList ++ body ∧ Scanned body [] ts.reverse rev ∧
    labels = String.mk (marks 'H' header.length ++ rev.reverse)

def Lexed (src : String) (ts : List Tok) : Prop := ∃ labels, Marked src ts labels

theorem Marked.lexed {src ts labels} (h : Marked src ts labels) : Lexed src ts := ⟨labels,h⟩

theorem Marked.coverage {src ts labels} (h : Marked src ts labels) :
    labels.length = src.length := by
  obtain ⟨body, rev, line, scanned, rfl⟩ := h
  have len := congrArg List.length line
  have rest := scanned.coverage
  simp [String.length] at len rest ⊢
  omega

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
    (labels : List Char) → Scanned start input rev labels →
    Option { p : List Tok × List Char // Scanned start [] p.1.reverse p.2 }
  | _, [], rev, labels, h => some ⟨(rev.reverse, labels), by simpa using h⟩
  | 0, _ :: _, _, _, _ => none
  | fuel+1, c :: cs, rev, labels, h => do
    if hb : blank c then scan fuel cs rev ('W' :: labels) (.space h hb)
    else
      let t ← candidate c cs
      let ⟨rest, eq⟩ ← consume t.spell.toList (c :: cs)
      if ok : t.valid rest then
        scan fuel rest (t :: rev) ((marks t.tag t.spell.length).reverse ++ labels)
          (.token (eq ▸ h) ok)
      else none

def lexMarked (src : String) : Option { p : List Tok × String // Marked src p.1 p.2 } := do
  let ⟨body, eq⟩ ← consume header.toList src.toList
  let ⟨(ts, rev), h⟩ ← scan (body.length + 1) body [] [] .beginScan
  return ⟨(ts, String.mk (marks 'H' header.length ++ rev.reverse)), body, rev, eq, h, rfl⟩

def lex (src : String) : Option { ts : List Tok // Lexed src ts } := do
  let ⟨p, h⟩ ← lexMarked src
  return ⟨p.1, h.lexed⟩

private def ascii (cs : List Char) : Prop :=
  cs.all (fun c => decide (c.utf8Size = 1)) = true

private theorem ascii_cons {c : Char} {cs} : ascii (c :: cs) ↔ c.utf8Size = 1 ∧ ascii cs := by
  simp [ascii]

private theorem ascii_append {xs ys : List Char} : ascii (xs ++ ys) ↔ ascii xs ∧ ascii ys := by
  simp [ascii]

private theorem ascii_reverse {cs : List Char} : ascii cs.reverse ↔ ascii cs := by
  simp [ascii, List.all_eq_true]

private theorem byte_length {s : String} (h : ascii s.toList) : s.utf8ByteSize = s.length := by
  cases s with
  | mk xs =>
    change ascii xs at h
    change String.utf8ByteSize.go xs = xs.length
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨hx, hs⟩ := ascii_cons.mp h
      rw [String.utf8ByteSize.go, ih hs, hx, List.length_cons]

private theorem ascii_char {c : Char} (h : c.toNat ≤ 127) : c.utf8Size = 1 := by
  have b : c.val ≤ 127 := UInt32.le_iff_toNat_le.mpr h
  exact if_pos b

private theorem blank_byte {c} (h : blank c = true) : c.utf8Size = 1 := by
  simp only [blank, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with rfl | ⟨_, small⟩
  · rfl
  · exact ascii_char (by omega)

private theorem follows_byte {c} (h : follows c = true) : c.utf8Size = 1 := by
  simp only [follows, initial, Char.isDigit, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (rfl | ⟨_, small⟩) | ⟨_, digit⟩
  · rfl
  · have b : c.toNat ≤ 122 := UInt32.le_iff_toNat_le.mp small
    exact ascii_char (by omega)
  · have b : c.toNat ≤ 57 := UInt32.le_iff_toNat_le.mp digit
    exact ascii_char (by omega)

private theorem digits_ascii (fuel n : Nat) (xs : List Char) (h : ascii xs) :
    ascii (Nat.toDigitsCore 10 fuel n xs) := by
  induction fuel generalizing n xs with
  | zero => exact h
  | succ f ih =>
    have digit : ∀ k : Fin 10, k.val.digitChar.utf8Size = 1 := by decide
    have hd := ascii_cons.mpr (And.intro (digit ⟨n % 10, Nat.mod_lt _ (by decide)⟩) h)
    rw [Nat.toDigitsCore]
    split
    · exact hd
    · exact ih _ _ hd

private theorem token_ascii {t : Tok} {rest} (h : t.valid rest = true) : ascii t.spell.toList := by
  cases t with
  | id s =>
    simp only [Tok.valid, Bool.and_eq_true] at h
    have all := List.all_eq_true.mp h.1.1.2
    exact List.all_eq_true.mpr (fun c hc => decide_eq_true (follows_byte (all c hc)))
  | lit n =>
    change ascii (Nat.toDigitsCore 10 (n+1) n [] ++ "ULL".toList)
    exact ascii_append.mpr ⟨digits_ascii _ _ _ rfl, rfl⟩
  | op op => cases op <;> rfl
  | _ => rfl

private theorem marks_ascii {tag : Char} (h : tag.utf8Size = 1) (n : Nat) :
    ascii (marks tag n) := by
  cases n with
  | zero => rfl
  | succ k =>
    refine ascii_cons.mpr ⟨h, List.all_eq_true.mpr ?_⟩
    intro c hc
    rw [(List.mem_replicate.mp hc).2]; rfl

private theorem Scanned.asciiAll {start rest rev labels} (h : Scanned start rest rev labels) :
    ascii labels ∧ (ascii rest → ascii start) := by
  induction h with
  | beginScan => exact ⟨rfl, id⟩
  | space _ hb ih =>
    exact ⟨ascii_cons.mpr ⟨rfl, ih.1⟩, fun tail => ih.2 (ascii_cons.mpr ⟨blank_byte hb, tail⟩)⟩
  | @token t _ _ _ _ valid ih =>
    have tag : t.tag.utf8Size = 1 := by cases t <;> rfl
    exact ⟨ascii_append.mpr ⟨ascii_reverse.mpr (marks_ascii tag _), ih.1⟩,
        fun tail => ih.2 (ascii_append.mpr ⟨token_ascii valid, tail⟩)⟩

/-- The source grammar and tag alphabet both use single-byte encodings.
    Consequently the character coverage theorem also counts file bytes. -/
theorem Marked.byteCoverage {src ts labels} (h : Marked src ts labels) :
    labels.utf8ByteSize = src.utf8ByteSize := by
  have count := h.coverage
  obtain ⟨body, rev, line, scanned, rfl⟩ := h
  have hs : ascii src.toList := by
    rw [line, ascii_append]
    exact ⟨rfl, scanned.asciiAll.2 rfl⟩
  have hl : ascii (marks 'H' header.length ++ rev.reverse) :=
    ascii_append.mpr ⟨marks_ascii rfl _, ascii_reverse.mpr scanned.asciiAll.1⟩
  rw [byte_length hs, byte_length (s:=String.mk _) hl, count]

end CLean
