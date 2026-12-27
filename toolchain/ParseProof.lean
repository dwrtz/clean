
namespace CLean.SelfParser

open NativeParse Arena

/-- Use the functions generated from checked.c and their audited
    contracts for the branch and condition decisions in parser.h. -/
def decisions : Decisions where
  right o m := (Scalar.cl_bind (Scalar.cl_prec (.ofNat o.code)) (.ofNat m)).toNat
  test o := Scalar.cl_test (Scalar.cl_prec (.ofNat o.code)) != 0
  level o m hm := by
    rw [(Scalar.cl_bind_spec _ _).2]
    have small : o.level + 1 < 2^64 := by cases o <;> decide
    simp only [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show m < 2^64 by omega),
      Nat.mod_eq_of_lt (show o.level < 2^64 by omega)]
    split <;> simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  flag o := by rw [Scalar.cl_test_spec]; cases o <;> rfl

variable {s : State 512} {ns : List String} {ts : List Tok} {r : NativeParse.Result 512}

def run (s : State 512) (ns : List String) (ts : List Tok) :=
  NativeParse.parse decisions (by unfold Capacity; decide) (ParserControl.depth + 1) s ns ts

theorem sound (ok : run s ns ts = some r) : Parsed ns ts r.body :=
  (correct ok).grammar

theorem storage (ok : run s ns ts = some r) :
    Valid r.arena ∧ r.arena.used.toNat = nodes r.body ∧ nodes r.body ≤ 512 ∧
    Visitor.Describes r.arena r.index.toNat r.body := by
  have cert := correct ok
  exact ⟨cert.valid,cert.footprint,cert.bounded,cert.tree⟩

theorem overflow (noFit : ∀ e, Parsed ns ts e → 512 < nodes e) :
    run s ns ts = none :=
  rejects noFit

/-- End-to-end result for the expression body, with the four streams
    obtained by the indexed arena traversal on the actual returned root. -/
theorem emit (ok : run s ns ts = some r) (ρ : Nat → UInt64) :
    let walk := ArenaC.traverse r.arena r.index.toNat 512
    let out := Visitor.collect r.arena walk.events
    walk.ok = true ∧ TextEval .c ns.length ρ out.c false (r.body.eval ρ) ∧
    TextEval .lean ns.length ρ out.lean false (r.body.eval ρ) ∧
    out.trace = tree r.body ∧ out.proposal = Visitor.term r.body := by
  have cert := correct ok
  obtain ⟨hcond,_,der⟩ := cert.grammar
  have result := cert.tree.semantics cert.valid der.well ρ
  rw [hcond] at result
  exact ⟨cert.traversal,result⟩


set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem profile : ParserControl.Certified cursorSource parserSource ∧
    ArenaC.Certified arenaSource 512 := by
  exact ⟨ParserControl.certify rfl rfl, ArenaC.certify (by unfold Capacity; decide) rfl⟩

def parseFile (s : State 512) (src : String) :=
  NativeParse.checkFile decisions (by unfold Capacity; decide) s src

theorem file {src : String} {f : NativeParse.File 512} (ok : parseFile s src = some f) :
    FileCorrect src f := checkFile_sound ok

private def initial : State 512 := ⟨0,fun _ => ⟨0,0,0,0,0,0,0⟩⟩

def replay := parseFile initial scalarSource

private theorem supported {x : UInt64} (positive : Scalar.cl_prec x ≠ 0) :
    ∃ o : Op, x = UInt64.ofNat o.code := by
  rw [Scalar.cl_prec_spec] at positive
  split at positive
  · exact ⟨.mul,by assumption⟩
  split at positive
  · next h => rcases h with h|h; exact ⟨.add,h⟩; exact ⟨.sub,h⟩
  split at positive
  · next h =>
      rcases h with h|h|h|h
      · exact ⟨.lt,h⟩
      · exact ⟨.gt,h⟩
      · exact ⟨.le,h⟩
      · exact ⟨.ge,h⟩
  split at positive
  · next h => rcases h with h|h; exact ⟨.ne,h⟩; exact ⟨.eq,h⟩
  split at positive
  · exact ⟨.band,by assumption⟩
  split at positive
  · exact ⟨.bxor,by assumption⟩
  split at positive
  · exact ⟨.bor,by assumption⟩
  · contradiction

/-- Once peek has excluded EOF and increment and decrement tokens, a nonzero RHS floor can only
    describe a known operator. The width, narrowing, strict RHS floor
    and condition bit all follow from the compiled helpers. -/
theorem dispatch (c next m : UInt64) (byte : c.toNat < 256) :
    let key := Scalar.cl_op c next
    let precedence := Scalar.cl_prec key
    let rhs := Scalar.cl_bind precedence m
    key.toNat < 512 ∧ key.toUInt16.toUInt64 = key ∧
    (rhs ≠ 0 ↔ ∃ o : Op, key = UInt64.ofNat o.code ∧ m ≤ UInt64.ofNat o.level) ∧
    ∀ o : Op, key = UInt64.ofNat o.code →
      (if key ≥ 256 then 2 else 1) = o.c.length ∧
      rhs = (if m ≤ UInt64.ofNat o.level then UInt64.ofNat (o.level+1) else 0) ∧
      Scalar.cl_test precedence = (if o.test then 1 else 0) := by
  dsimp only
  obtain ⟨narrow,cast⟩ := (Scalar.cl_op_spec c next).2 byte
  refine ⟨narrow,cast,⟨?_,?_⟩,?_⟩
  · intro taken
    have nz : Scalar.cl_prec (Scalar.cl_op c next) ≠ 0 := by
      intro zero
      rw [zero,(Scalar.cl_bind_spec .mul m).1] at taken
      exact taken rfl
    obtain ⟨o,eq⟩ := supported nz
    refine ⟨o,eq,?_⟩
    rw [eq,(Scalar.cl_bind_spec _ _).2] at taken
    split at taken <;> simp_all
  · rintro ⟨o,eq,level⟩
    rw [eq,(Scalar.cl_bind_spec _ _).2,if_pos level]
    cases o <;> decide
  · intro o eq
    rw [eq]
    exact ⟨by cases o <;> decide,(Scalar.cl_bind_spec o m).2,Scalar.cl_test_spec o⟩


def code (c : Char) := UInt64.ofNat c.toNat
def space (c : Char) := Scalar.cl_space (code c) != 0
def letter (c : Char) := Scalar.cl_letter (code c) != 0
def digit (c : Char) := Scalar.cl_digit (code c) != 0
def cont (c : Char) := letter c || digit c

private theorem code_nat (c : Char) : (code c).toNat = c.val.toNat := by
  have h := c.val.toNat_lt
  exact Nat.mod_eq_of_lt (by omega : c.val.toNat < 2^64)

/-- All promoted characters, including all 256 byte values. -/
theorem classification (c : Char) :
    space c = blank c ∧ letter c = CLean.initial c ∧ digit c = c.isDigit ∧
    cont c = follows c := by
  have eq : ∀ k : Char, c = k ↔ c.val.toNat = k.val.toNat := by
    intro k
    cases c; cases k
    simp [UInt32.toNat_inj]
  have s : space c = blank c := by
    rw [Bool.eq_iff_iff]
    simp only [space,blank,bne_iff_ne,Scalar.cl_space_spec, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq,beq_iff_eq,eq,UInt64.le_iff_toNat_le,← UInt64.toNat_inj,code_nat]
    rfl
  have l : letter c = CLean.initial c := by
    rw [Bool.eq_iff_iff]
    simp only [letter,CLean.initial,bne_iff_ne,Scalar.cl_letter_spec,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,eq,Char.le_def,UInt32.le_iff_toNat_le,
      UInt64.le_iff_toNat_le,← UInt64.toNat_inj,code_nat]
    rfl
  have d : digit c = c.isDigit := by
    rw [Bool.eq_iff_iff]
    simp only [digit,Char.isDigit,bne_iff_ne,Scalar.cl_digit_spec,Bool.and_eq_true,
      decide_eq_true_eq,ge_iff_le,UInt32.le_iff_toNat_le,UInt64.le_iff_toNat_le,code_nat]
    rfl
  exact ⟨s,l,d,by simp [cont,follows,l,d]⟩

def digits : UInt64 → List Char → Option UInt64
  | value, [] => some value
  | value, c::cs => do
    let d := UInt64.ofNat (c.toNat - 48)
    if Scalar.cl_fits value d = 0 then none
    else digits (Scalar.cl_push value d) cs

def decimal (n : Nat) (cs : List Char) :=
  cs.foldl (fun z c => z*10 + (c.toNat - 48)) n

private theorem lower (cs : List Char) (n : Nat) : n ≤ decimal n cs := by
  induction cs generalizing n with
  | nil => exact Nat.le_refl _
  | cons c cs ih => exact Nat.le_trans (by omega) (ih (n*10 + (c.toNat - 48)))

/-- Every length of digit run agrees with mathematical decimal conversion.
    Overflow at any point rejects, including at the last decimal place. -/
theorem numeral (cs : List Char) (n : UInt64) (valid : cs.all Char.isDigit = true) :
    (digits n cs).map (·.toNat) =
    if decimal n.toNat cs < 2^64 then some (decimal n.toNat cs) else none := by
  induction cs generalizing n with
  | nil => exact (if_pos n.toNat_lt).symm
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at valid
    have bound : c.toNat ≤ 57 := by
      have h := valid.1
      simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq] at h
      exact UInt32.le_iff_toNat_le.mp h.2
    let d := UInt64.ofNat (c.toNat - 48)
    have eq : d.toNat = c.toNat - 48 := Nat.mod_eq_of_lt (by omega)
    have small : d.toNat < 10 := by omega
    change (if Scalar.cl_fits n d = 0 then none else digits (Scalar.cl_push n d) cs).map _ =
      if decimal (n.toNat*10 + (c.toNat - 48)) cs < 2^64 then
        some (decimal (n.toNat*10 + (c.toNat - 48)) cs) else none
    split
    · next fail =>
        have no := mt (Scalar.cl_fits_spec n d small).mpr (fun h => h fail)
        have h := lower cs (n.toNat*10 + (c.toNat - 48))
        rw [if_neg (by omega)]; rfl
    · next fits =>
        rw [ih _ valid.2,Scalar.cl_push_spec n d small fits,eq,Nat.mul_comm 10]


private def opKey : Nat → Option Op
  | 124 => some .bor | 94 => some .bxor | 38 => some .band
  | 317 => some .eq | 289 => some .ne | 60 => some .lt
  | 62 => some .gt | 316 => some .le | 318 => some .ge
  | 43 => some .add | 45 => some .sub | 42 => some .mul
  | _ => none

private def punct : Char → Option Tok
  | '(' => some .lp | ')' => some .rp | '{' => some .lb | '}' => some .rb
  | ':' => some .colon | '?' => some .q | ';' => some .semi | ',' => some .comma
  | _ => none

/-- Tokenize by the scanner's scalar decisions, keeping the cursor's unconsumed
    suffix. Invalid input is rejected as soon as the token cannot occur in
    a complete program. -/
private def tokenAt (c : Char) (cs : List Char) : Option (Tok × Nat × List Char) := do
  if letter c then
    let name := c :: cs.takeWhile cont
    guard (name.length < 64)
    return (.id (String.mk name), name.length, cs.dropWhile cont)
  if digit c then
    guard (!(c == '0' && cs.head?.any digit))
    let ds := c :: cs.takeWhile digit
    let value ← digits 0 ds
    match cs.dropWhile digit with
    | 'U' :: 'L' :: 'L' :: tail =>
      guard (!tail.head?.any cont)
      return (.lit value.toNat, ds.length+3, tail)
    | _ => none
  if let some t := punct c then return (t,1,cs)
  guard (c.toNat < 256)
  let next := ((cs.head?).map code).getD 0
  guard (!((c == '+' || c == '-' || c == '&' || c == '|') && next == code c))
  let op := Scalar.cl_op (code c) next
  guard (Scalar.cl_prec op != 0)
  let o ← opKey op.toNat
  if op ≥ 256 then return (.op o,2,cs.drop 1)
  return (.op o,1,cs)

private def scanAux : Nat → List Char → List Tok → List Char → Option (List Tok × String)
  | _, [], ts,rev => some (ts.reverse,String.mk rev.reverse)
  | 0, _::_, _,_ => none
  | fuel+1, c :: cs, ts,rev => do
    if space c then scanAux fuel cs ts ('W' :: rev)
    else
      let (item,n,rest) ← tokenAt c cs
      scanAux fuel rest (item :: ts) ((marks item.tag n).reverse ++ rev)

def scan (src : String) : Option (List Tok × String) := do
  guard (header.toList.isPrefixOf src.toList)
  scanAux src.length (src.toList.drop header.length) [] (marks 'H' header.length).reverse

private theorem lexical {src : String} {f : NativeParse.File 512}
    (ok : parseFile s src = some f) :
    ∃ p, lexMarked src = some p ∧ p.val.2 = f.labels := by
  simp only [parseFile,NativeParse.checkFile,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨p,h,_,_,e⟩ := ok
  split at e
  · refine ⟨p,h,?_⟩
    cases Option.some.inj e
    rfl
  · contradiction

/- A single kernel reduction runs the native parser model on the exact
    scalar implementation. Compare names, parameter order, every subterm
    and the byte markers with the independently checked compiler output. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 48000000 in
private theorem replay_eq :
    replay.map (fun f => (f.functions,f.labels)) =
      some (Scalar.Translation.program,Scalar.Translation.tokens) ∧
    scan scalarSource = (lexMarked scalarSource).map Subtype.val := by decide +kernel

theorem self :
    ∃ f, replay = some f ∧ FileCorrect scalarSource f ∧
      f.functions = Scalar.Translation.program ∧ f.labels = Scalar.Translation.tokens ∧
      Accepted scalarSource f.labels Scalar.Translation.ast Scalar.Translation.native
        Scalar.Translation.defs f.functions := by
  have h := replay_eq.1
  cases eq : replay with
  | none => rw [eq] at h; contradiction
  | some f =>
    rw [eq] at h
    have both : (f.functions,f.labels) =
        (Scalar.Translation.program,Scalar.Translation.tokens) := Option.some.inj h
    have same := Prod.mk.inj both
    refine ⟨f,rfl,file eq,same.1,same.2,?_⟩
    rw [same.1,same.2]
    exact Scalar.Translation.verified

theorem scanner :
    ∃ p, lexMarked scalarSource = some p ∧ scan scalarSource = some p.val ∧
      p.val.2 = Scalar.Translation.tokens ∧ Marked scalarSource p.val.1 p.val.2 := by
  obtain ⟨f,ok,_,_,tags,_⟩ := self
  obtain ⟨p,h,labels⟩ := lexical ok
  exact ⟨p,h,by rw [replay_eq.2,h]; rfl,labels.trans tags,p.property⟩

example : scan (header ++ "18446744073709551616ULL") = none ∧
    scan (header ++ "01ULL") = none ∧ scan (header ++ "1ULLx") = none ∧
    scan (header ++ "a++b") = none ∧ scan (header ++ "x&&y") = none ∧
    scan (header ++ "x|=y") = none ∧ scan (header ++ "xĽy") = none ∧
    (scan (header ++ "18446744073709551615ULL<=x")).map Prod.fst =
      some [.lit (2^64-1),.op .le,.id "x"] := by decide +kernel

end CLean.SelfParser
