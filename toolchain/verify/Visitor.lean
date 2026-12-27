import ArenaOps
import Validate

/-!
Scalar expression visitors, connected to the arena's indexed walk.
Each emitted field is a string of bytes after UTF-8 encoding.
-/
namespace CLean.Visitor
open Arena

def litRecord (v : UInt64) : Record := ⟨512,v,0,0,0,0,0⟩
def argRecord (v : UInt64) : Record := ⟨513,v,0,0,0,0,0⟩
def binRecord (o : Op) (x y : UInt32) : Record :=
  ⟨UInt16.ofNat o.code,0,if o.test then 1 else 0,2,x,y,0⟩
def iteRecord (x y z : UInt32) : Record := ⟨63,0,0,3,x,y,z⟩

variable {cap : Nat}

inductive Describes (s : State cap) : Nat → Expr → Prop where
  | lit {i v} (read : get s i = some (litRecord v)) : Describes s i (.lit v.toNat)
  | arg {i v} (read : get s i = some (argRecord v)) : Describes s i (.arg v.toNat)
  | bin {i o x y a b} (read : get s i = some (binRecord o x y))
      (left : Describes s x.toNat a) (right : Describes s y.toNat b) :
      Describes s i (.bin o a b)
  | ite {i x y z g a b} (read : get s i = some (iteRecord x y z))
      (guard : Describes s x.toNat g) (yes : Describes s y.toNat a)
      (no : Describes s z.toNat b) : Describes s i (.ite g a b)

theorem Describes.live {s : State cap} {i e} (h : Describes s i e) :
    i < s.used.toNat := by
  cases h with
  | lit r | arg r | bin r | ite r => exact (get_safe r).1.2

theorem Describes.stable {s : State cap} {i e} (h : Describes s i e)
    (hc : Capacity cap) (n : Record) : Describes (store s n).2 i e := by
  induction h with
  | lit r => exact .lit ((store_prefix hc s n (get_safe r).1.2).trans r)
  | arg r => exact .arg ((store_prefix hc s n (get_safe r).1.2).trans r)
  | bin r _ _ ha hb =>
    exact .bin ((store_prefix hc s n (get_safe r).1.2).trans r) ha hb
  | ite r _ _ _ hg ha hb =>
    exact .ite ((store_prefix hc s n (get_safe r).1.2).trans r) hg ha hb

/-! Independent serializer of the fourth output. This is compared to
    the proposed term while it is still data, before elaboration. -/
def ctor : Op → String
  | .bor => ".bor" | .bxor => ".bxor" | .band => ".band"
  | .eq => ".eq" | .ne => ".ne" | .lt => ".lt" | .le => ".le"
  | .gt => ".gt" | .ge => ".ge" | .add => ".add" | .sub => ".sub" | .mul => ".mul"

def term : Expr → String
  | .lit n => "(.lit " ++ toString n ++ ")"
  | .arg n => "(.arg " ++ toString n ++ ")"
  | .bin op a b => "(.bin " ++ ctor op ++ " " ++ term a ++ " " ++ term b ++ ")"
  | .ite g a b => "(.ite " ++ term g ++ " " ++ term a ++ " " ++ term b ++ ")"

def termFn (f : Fn) :=
  "⟨\"" ++ f.name ++ "\", [" ++ String.intercalate ", "
    (f.params.map fun s => "\"" ++ s ++ "\"") ++ "], " ++ term f.body ++ "⟩"

def termUnit (fs : List Fn) := "[" ++ String.intercalate ",\n " (fs.map termFn) ++ "]"

/-! Small output program. The same branch tests, calls, format pieces,
    and tagged operator table determine the checked C in VisitorSource
    and the changes to the streams here. -/
inductive Test where
  | num | arg | lean | entry | last | op | one | ite | leanIte

def Test.run (n : Record) (phase : Nat) (t : Target) : Test → Bool
  | .num => n.op == 512
  | .arg => n.op == 513
  | .lean => decide (t = .lean)
  | .entry => phase == 0
  | .last => phase == n.arity.toNat
  | .op => n.op != 63
  | .one => phase == 1
  | .ite => n.op == 63
  | .leanIte => decide (t = .lean) && n.op == 63

def operators : List Op := [.bor,.bxor,.band,.eq,.ne,.lt,.gt,.le,.ge,.add,.sub,.mul]

def decode (op : UInt16) := operators.find? (fun o => o.code == op.toNat)

theorem decode_code (op : Op) : decode (UInt16.ofNat op.code) = some op := by
  cases op <;> rfl

inductive Write where
  | text (s : String)
  | value (pre post : String)
  | trace
  | symbol
  | constructor

def Write.run (n : Record) (t : Target) : Write → String
  | .text s => s
  | .value pre post => pre ++ toString n.value.toNat ++ post
  | .trace => "op " ++ toString n.op.toNat ++ " " ++ toString n.condition.toNat ++ "\n"
  | .symbol => match decode n.op with
    | some o => " " ++ o.symbol t ++ " "
    | none => ""
  | .constructor => match decode n.op with
    | some o => "(.bin " ++ ctor o ++ " "
    | none => ""

inductive Cmd where
  | put (w : Write)
  | branch (test : Test) (yes no : Cmd)

def Cmd.run (n : Record) (p : Nat) (t : Target) : Cmd → String
  | .put w => w.run n t
  | .branch test yes no =>
    if test.run n p t then yes.run n p t else no.run n p t

def emit : Cmd :=
  .branch .num
    (.branch .lean (.put (.value "(" " : UInt64)")) (.put (.value "" "ULL")))
  (.branch .arg (.put (.value "v" ""))
  (.branch .entry (.branch .leanIte (.put (.text "(if ")) (.put (.text "(")))
  (.branch .last (.put (.text ")"))
  (.branch .op (.put .symbol)
  (.branch .one (.branch .lean (.put (.text " then ")) (.put (.text " ? ")))
    (.branch .lean (.put (.text " else ")) (.put (.text " : "))))))))

def traceNode : Cmd :=
  .branch .num (.put (.value "lit " "\n"))
  (.branch .arg (.put (.value "arg " "\n")) (.put .trace))

def termNode : Cmd :=
  .branch .num (.put (.value "(.lit " ")"))
  (.branch .arg (.put (.value "(.arg " ")"))
  (.branch .entry (.branch .ite (.put (.text "(.ite ")) (.put .constructor))
    (.branch .last (.put (.text ")")) (.put (.text " ")))))

structure Out where
  c : String
  lean : String
  trace : String
  proposal : String
  deriving Repr, DecidableEq

def empty : Out := ⟨"","","",""⟩

def Out.cat (a b : Out) : Out :=
  ⟨a.c ++ b.c,a.lean ++ b.lean,a.trace ++ b.trace,a.proposal ++ b.proposal⟩

def expected (e : Expr) : Out := ⟨render .c e,render .lean e,tree e,term e⟩

def visit (n : Record) (phase : Nat) : Out :=
  ⟨emit.run n phase .c, emit.run n phase .lean,
    if phase = 0 then traceNode.run n phase .c else "", termNode.run n phase .lean⟩

def collect (s : State cap) : List Event → Out
  | [] => empty
  | (i,p)::es => (match get s i with
    | none => empty
    | some n => visit n p).cat (collect s es)

private theorem cat_assoc (a b c : Out) : (a.cat b).cat c = a.cat (b.cat c) := by
  simp [Out.cat, String.append_assoc]

theorem collect_append (s : State cap) (a b : List Event) :
    collect s (a ++ b) = (collect s a).cat (collect s b) := by
  induction a with
  | nil => simp [collect, empty, Out.cat]
  | cons e tail ih => simp only [List.cons_append,collect,ih,cat_assoc]

private theorem collect_one {i n} {s : State cap} (read : get s i = some n) (p : Nat) :
    collect s [(i,p)] = visit n p := by
  simp [collect, read, empty, Out.cat]

private theorem visit_lit (v : UInt64) : visit (litRecord v) 0 = expected (.lit v.toNat) := by
  simp [visit, litRecord, Cmd.run, Test.run, Write.run, emit, traceNode, termNode,
    expected, render, tree, term]

private theorem visit_arg (v : UInt64) : visit (argRecord v) 0 = expected (.arg v.toNat) := by
  simp [visit, argRecord, Cmd.run, Test.run, Write.run, emit, traceNode, termNode,
    expected, render, tree, term]

private theorem visit_bin (o : Op) (x y : UInt32) (a b : Expr) :
    let n := binRecord o x y
    ((((visit n 0).cat (expected a)).cat (visit n 1)).cat (expected b)).cat (visit n 2) =
      expected (.bin o a b) := by
  have entry : visit (binRecord o x y) 0 =
      ⟨"(", "(", "op " ++ toString o.code ++ (if o.test then " 1\n" else " 0\n"),
        "(.bin " ++ ctor o ++ " "⟩ := by
    cases o <;> simp [visit,binRecord,Cmd.run,Test.run,Write.run,emit,termNode,traceNode,
      Op.test,Op.code,decode,operators] <;> rfl
  have sep : visit (binRecord o x y) 1 =
      ⟨" " ++ o.symbol .c ++ " ", " " ++ o.symbol .lean ++ " ", "", " "⟩ := by
    cases o <;> rfl
  have close : visit (binRecord o x y) 2 = ⟨")",")","",")"⟩ := by cases o <;> rfl
  simp [entry,sep,close,Out.cat,expected,render,tree,term,String.append_assoc]

private theorem visit_ite (x y z : UInt32) (g a b : Expr) :
    let n := iteRecord x y z
    ((((((visit n 0).cat (expected g)).cat (visit n 1)).cat
      (expected a)).cat (visit n 2)).cat (expected b)).cat (visit n 3) =
      expected (.ite g a b) := by
  have entry : visit (iteRecord x y z) 0 = ⟨"(", "(if ", "op 63 0\n", "(.ite "⟩ := by
    simp [visit,iteRecord,Cmd.run,Test.run,Write.run,emit,termNode,traceNode]
    rfl
  have yes : visit (iteRecord x y z) 1 = ⟨" ? "," then ",""," "⟩ := rfl
  have no : visit (iteRecord x y z) 2 = ⟨" : "," else ",""," "⟩ := rfl
  have close : visit (iteRecord x y z) 3 = ⟨")",")","",")"⟩ := rfl
  simp [entry,yes,no,close,Out.cat,expected,render,tree,term,String.append_assoc]

private theorem live_record {s : State cap} {i n} (ok : Valid s) (r : get s i = some n) :
    n.Valid i := by
  obtain ⟨live,_,j,rfl,rfl⟩ := get_safe r
  exact ok.2 j live.2

private theorem walk_events {s : State cap} {i limit n} (ok : Valid s)
    (r : get s i = some n) (active : i < limit) :
    (walk s i limit).events = (children i n (fun j => walk s j i)).events := by
  rw [walk, if_pos active, r]
  simp [(live_record ok r).1]

private theorem binary_events {s : State cap} {i limit o x y} (ok : Valid s)
    (r : get s i = some (binRecord o x y)) (active : i < limit) :
    (walk s i limit).events =
    [(i,0)] ++ (walk s x.toNat i).events ++ [(i,1)] ++ (walk s y.toNat i).events ++ [(i,2)] := by
  have h := live_record ok r
  have live := (get_safe r).1.2
  have ox := h.2.1 (by simp [binRecord])
  have oy := h.2.2.1 (by simp [binRecord])
  rw [walk_events ok r active]
  have hx := walk_complete ok (Nat.lt_trans ox live) ox
  have hy := walk_complete ok (Nat.lt_trans oy live) oy
  simp [binRecord] at hx hy
  simp [children, Result.resume, binRecord, hx, hy]

private theorem ternary_events {s : State cap} {i limit x y z} (ok : Valid s)
    (r : get s i = some (iteRecord x y z)) (active : i < limit) :
    (walk s i limit).events =
    [(i,0)] ++ (walk s x.toNat i).events ++ [(i,1)] ++ (walk s y.toNat i).events ++ [(i,2)] ++
      (walk s z.toNat i).events ++ [(i,3)] := by
  have h := live_record ok r
  have live := (get_safe r).1.2
  have ox := h.2.1 (by simp [iteRecord])
  have oy := h.2.2.1 (by simp [iteRecord])
  have oz := h.2.2.2 (by simp [iteRecord])
  rw [walk_events ok r active]
  have hx := walk_complete ok (Nat.lt_trans ox live) ox
  have hy := walk_complete ok (Nat.lt_trans oy live) oy
  have hz := walk_complete ok (Nat.lt_trans oz live) oz
  simp [iteRecord] at hx hy hz
  simp [children, Result.resume, iteRecord, hx, hy, hz]

private theorem walk_correct {s : State cap} {i limit e} (h : Describes s i e)
    (ok : Valid s) (active : i < limit) :
    collect s (walk s i limit).events = expected e := by
  induction h generalizing limit with
  | lit r =>
    rw [walk_events ok r active]
    exact (collect_one r 0).trans (visit_lit _)
  | arg r =>
    rw [walk_events ok r active]
    exact (collect_one r 0).trans (visit_arg _)
  | bin r _ _ left right =>
    have rank := live_record ok r
    rw [binary_events ok r active]
    simp only [collect_append,collect_one r]
    rw [left (rank.2.1 (by simp [binRecord])), right (rank.2.2.1 (by simp [binRecord]))]
    exact visit_bin _ _ _ _ _
  | ite r _ _ _ guard yes no =>
    have rank := live_record ok r
    rw [ternary_events ok r active]
    simp only [collect_append,collect_one r]
    rw [guard (rank.2.1 (by simp [iteRecord])), yes (rank.2.2.1 (by simp [iteRecord])),
        no (rank.2.2.2 (by simp [iteRecord]))]
    exact visit_ite _ _ _ _ _ _

theorem Describes.outputs {s : State cap} {i e} (h : Describes s i e) (ok : Valid s) :
    (ArenaC.traverse s i cap).ok = true ∧
    collect s (ArenaC.traverse s i cap).events = expected e := by
  have active := Nat.lt_of_lt_of_le h.live ok.1
  rw [ArenaC.traverse_eq]
  exact ⟨walk_complete ok h.live active, walk_correct h ok active⟩

theorem Describes.semantics {s : State cap} {i e} (h : Describes s i e)
    (ok : Valid s) {arity : Nat} (well : e.well arity = true) (ρ : Nat → UInt64) :
    let out := collect s (ArenaC.traverse s i cap).events
    TextEval .c arity ρ out.c e.condition (e.eval ρ) ∧
    TextEval .lean arity ρ out.lean e.condition (e.eval ρ) ∧
    out.trace = tree e ∧ out.proposal = term e := by
  rw [(h.outputs ok).2]
  exact ⟨render_correct _ _ _ e well,render_correct _ _ _ e well,rfl,rfl⟩

def parse (src : String) : Option (List Fn × String) := do
  let r ← lexMarked src
  let fs ← parseProgram r.val.1
  return (fs,r.val.2)

/-- Every emitted byte is determined by the original input. The last
    field is checked before the proposed term is given to Lean as code. -/
structure Complete (src tokens ast native defs proposal : String) (fs : List Fn) : Prop where
  accepted : Accepted src tokens ast native defs fs
  parsed : parse src = some (fs,tokens)
  sourceC : native = emitC fs
  sourceLean : defs = emitLean fs
  termText : proposal = termUnit fs

variable {src tokens ast native defs proposal : String} {fs : List Fn}

theorem complete (h : validate src tokens ast native defs = .ok fs)
    (termCheck : proposal = termUnit fs) :
    Complete src tokens ast native defs proposal fs := by
  have ready := validate_sound h
  unfold validate certify at h
  split at h
  next ts tags _ scanner =>
    split at h
    · contradiction
    next parsed parser =>
      split at h <;> try contradiction
      split at h <;> try contradiction
      next hm =>
        split at h <;> try contradiction
        next hc =>
          split at h <;> try contradiction
          next hl =>
            have eq : parsed = fs := Except.ok.inj h
            subst parsed
            exact ⟨ready, by simp [parse, scanner, parser, hm], hc, hl, termCheck⟩
  · contradiction

/-- Different programs or stream bytes cannot both certify against one
    source, even if two versions happen to compile to identical code. -/
theorem unique {tok' ast' c' lean' proposal' fs'}
    (a : Complete src tokens ast native defs proposal fs)
    (b : Complete src tok' ast' c' lean' proposal' fs') :
    fs = fs' ∧ tokens = tok' ∧ ast = ast' ∧ native = c' ∧ defs = lean' ∧ proposal = proposal' := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (a.parsed.symm.trans b.parsed))
  exact ⟨rfl,rfl,a.accepted.tree_matches.trans b.accepted.tree_matches.symm,
    a.sourceC.trans b.sourceC.symm, a.sourceLean.trans b.sourceLean.symm,
    a.termText.trans b.termText.symm⟩

/-- Any shorter stream prevents certification, regardless of all other
    streams. This includes partial writes of multibyte Unicode symbols. -/
theorem truncation {tok' ast' c' lean' proposal' fs'}
    (ok : Complete src tokens ast native defs proposal fs)
    (short : tok'.utf8ByteSize < tokens.utf8ByteSize ∨ ast'.utf8ByteSize < ast.utf8ByteSize ∨
      c'.utf8ByteSize < native.utf8ByteSize ∨ lean'.utf8ByteSize < defs.utf8ByteSize ∨
      proposal'.utf8ByteSize < proposal.utf8ByteSize) :
    ¬ Complete src tok' ast' c' lean' proposal' fs' := by
  intro other
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := unique ok other
  simp at short
end CLean.Visitor
