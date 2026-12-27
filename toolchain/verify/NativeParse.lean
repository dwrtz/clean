import Visitor
import ParserControl

/-!
Token semantics for the scalar expression routine in parser.h.
The input is an arbitrary list of classified tokens. Each recursive
descent carries its own depth budget. Iterating over binary operators
does not charge that budget. Each accepted atom and operator performs
the corresponding checked postorder record append as part of parsing.
-/
namespace CLean.NativeParse

open Arena Visitor

/-- The scalar operator decisions used by the C routine. The self-check
    instantiates these with generated, independently certified functions. -/
structure Decisions where
  right : Op → Nat → Nat
  test : Op → Bool
  level : ∀ o m, m ≤ 8 → right o m = if m ≤ o.level then o.level + 1 else 0
  flag : ∀ o, test o = o.test

def reference : Decisions where
  right o m := if m ≤ o.level then o.level + 1 else 0
  test := Op.test
  level _ _ _ := rfl
  flag _ := rfl

def nodes : Expr → Nat
  | .lit _ | .arg _ => 1
  | .bin _ a b => nodes a + nodes b + 1
  | .ite g a b => nodes g + nodes a + nodes b + 1

variable {cap : Nat} {s t u : State cap} {names : List String} {ts more : List Tok}

/-- Any sequence of successful appends leaves every previously built
    tree valid, including a saved left operand across the RHS parse. -/
structure Growth (s t : State cap) (n : Nat) : Prop where
  valid : Valid s → Valid t
  size : t.used.toNat = s.used.toNat + n
  stable : ∀ {i e}, Describes s i e → Describes t i e

theorem Growth.thenDo {m n : Nat} (a : Growth s t m) (b : Growth t u n) : Growth s u (m+n) :=
  ⟨fun h => b.valid (a.valid h), by rw [b.size,a.size,Nat.add_assoc],
    fun h => b.stable (a.stable h)⟩

private structure Pushed (s : State cap) (n : Record) where
  arena : State cap
  grows : Growth s arena 1
  read : get arena s.used.toNat = some n

private def push (hc : Capacity cap) (s : State cap) (n : Record) : Option (Pushed s n) :=
  if ok : ArenaC.denied s n = false then
    some ⟨(ArenaC.append s n).2, by
      rw [ArenaC.append_eq]
      have ha := (ArenaC.checkStore s n).mp ok
      rcases store_safe hc s n with ⟨bad,_⟩ | ⟨_,_,_,size,_⟩
      · contradiction
      · exact ⟨fun h => store_preserves hc h n, size, fun h => h.stable hc n⟩, by
      rw [ArenaC.append_eq]
      have ha := (ArenaC.checkStore s n).mp ok
      have h := store_read hc ha
      rwa [show (store s n).1 = s.used.toNat from by simp [store,ha]] at h⟩
  else none

theorem full (h : cap ≤ s.used.toNat) (n : Record) :
    ArenaC.append s n = (cap,s) := by
  have disabled : ¬permittedStore s n := fun ok => (Nat.not_lt.mpr h) ok.1
  rw [ArenaC.append_eq, store, if_neg disabled]

structure Value (s : State cap) (expr : Expr) where
  arena : State cap
  index : UInt32
  grows : Growth s arena (nodes expr)
  tree : Describes arena index.toNat expr

def Value.condition {e : Expr} (v : Value s e) : Option Bool :=
  (ArenaC.lookup v.arena v.index.toNat).map (fun n => n.condition != 0)

theorem Value.flag {e : Expr} (v : Value s e) : v.condition = some e.condition := by
  unfold condition
  rw [ArenaC.lookup_eq]
  have ht := v.tree
  generalize hi : v.index.toNat = i at ht ⊢
  cases ht with
  | lit r | arg r | ite r => rw [r]; rfl
  | @bin _ o _ _ _ _ r => rw [r]; cases o <;> rfl

private def literal (hc : Capacity cap) (s : State cap) (n : Nat) (fits : n < 2^64) :
    Option (Value s (.lit n)) := do
  let a ← push hc s (litRecord (UInt64.ofNat n))
  have eq : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt fits]
  return ⟨a.arena, s.used, a.grows, by simpa only [eq] using Describes.lit a.read⟩

private def argument (hc : Capacity cap) (s : State cap) (i : Nat) (fits : i < 2^64) :
    Option (Value s (.arg i)) := do
  let a ← push hc s (argRecord (UInt64.ofNat i))
  have eq : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt fits]
  return ⟨a.arena, s.used, a.grows, by simpa only [eq] using Describes.arg a.read⟩

private def opNode (d : Decisions) (o : Op) (i j : UInt32) : Record :=
  ⟨UInt16.ofNat o.code,0,if d.test o then 1 else 0,2,i,j,0⟩

private def binary (d : Decisions) (hc : Capacity cap) (o : Op)
    {a b : Expr} (x : Value s a) (y : Value x.arena b) : Option (Value s (.bin o a b)) := do
  let r ← push hc y.arena (opNode d o x.index y.index)
  have h : get r.arena y.arena.used.toNat = some (binRecord o x.index y.index) := by
    simpa only [opNode,binRecord,d.flag] using r.read
  return ⟨r.arena,y.arena.used,(x.grows.thenDo y.grows).thenDo r.grows,
    .bin h (r.grows.stable (y.grows.stable x.tree)) (r.grows.stable y.tree)⟩

private def conditional (hc : Capacity cap) {g a b : Expr}
    (c : Value s g) (x : Value c.arena a) (y : Value x.arena b) :
    Option (Value s (.ite g a b)) := do
  let r ← push hc y.arena (iteRecord c.index x.index y.index)
  return ⟨r.arena,y.arena.used,((c.grows.thenDo x.grows).thenDo y.grows).thenDo r.grows,
    .ite r.read (r.grows.stable (y.grows.stable (x.grows.stable c.tree)))
      (r.grows.stable (y.grows.stable x.tree)) (r.grows.stable y.tree)⟩

/-- The accumulated left operand, including the unconsumed suffix. The
    last clause is an invariant of the C loop, never a runtime check. -/
private structure Left (ns : List String) (m : Nat) (s : State cap) (input : List Tok) where
  e : Expr
  val : Value s e
  rest : List Tok
  level : Nat
  high : m ≤ level
  witness : ∃ xs, input = xs ++ rest ∧ Derives ns level xs e
  next : ∀ {o ys}, rest = .op o :: ys → o.level ≤ level

private structure Done (ns : List String) (m : Nat) (s : State cap) (input : List Tok)
    extends Left ns m s input where
  stop : ∀ {o ys}, rest = .op o :: ys → o.level < m

variable {m : Nat}

private theorem maxLevel (o : Op) : o.level ≤ 8 := by cases o <;> decide

private def group (v : Done names 0 s ts) (close : v.rest = .rp :: more) (hm : m ≤ 8) :
    Left names m s (.lp :: ts) :=
  ⟨v.e, v.val, more, 8, hm, by
    obtain ⟨xs, eq, d⟩ := v.witness
    exact ⟨_, by simp [eq,close], .group d⟩, fun {o} {_} _ => maxLevel o⟩

private def combine {o : Op} (l : Left names m s ts) (next : l.rest = .op o :: more)
    (r : Done names (o.level+1) l.val.arena more) (hi : m ≤ o.level)
    (hx : l.e.condition = false) (hy : r.e.condition = false)
    (v : Value s (.bin o l.e r.e)) : Left names m s ts :=
  ⟨_, v, r.rest, o.level, hi, by
    obtain ⟨xs, le, ld⟩ := l.witness
    obtain ⟨ys, re, rd⟩ := r.witness
    exact ⟨_, by simp [le,next,re], .bin ld rd (l.next next) r.high hx hy⟩,
    fun h => Nat.le_of_lt_succ (r.stop h)⟩

private def ternary {tail : List Tok} (g : Left names 0 s ts) (q : g.rest = .q :: more)
    (x : Done names 0 g.val.arena more) (colon : x.rest = .colon :: tail)
    (y : Done names 0 x.val.arena tail)
    (hg : g.e.condition = true) (hx : x.e.condition = false) (hy : y.e.condition = false)
    (v : Value s (.ite g.e x.e y.e)) : Done names 0 s ts :=
  ⟨⟨_,v,y.rest,0,Nat.le_refl _,by
    obtain ⟨gs, ge, gd⟩ := g.witness
    obtain ⟨xs, xe, xd⟩ := x.witness
    obtain ⟨ys, ye, yd⟩ := y.witness
    exact ⟨_, by simp [ge,q,xe,colon,ye], .ite gd xd yd hg hx hy⟩,
    fun h => Nat.le_of_lt (y.stop h)⟩, y.stop⟩

private def Start (names : List String) (cap : Nat) :=
  (m : Nat) → m ≤ 8 → (s : State cap) → (ts : List Tok) → Option (Done names m s ts)

private def suffix {names : List String} (hc : Capacity cap) (call : Start names cap)
    (l : Left names m s ts) (stop : ∀ {o ys}, l.rest = .op o :: ys → o.level < m) :
    Option (Done names m s ts) := do
  match m with
  | _+1 => return ⟨l,stop⟩
  | 0 =>
    match q : l.rest with
    | .q :: rest =>
      if hg : l.val.condition = some true then
        let x ← call 0 (by decide) l.val.arena rest
        match colon : x.rest with
        | .colon :: tail =>
          let y ← call 0 (by decide) x.val.arena tail
          if ok : x.val.condition = some false ∧ y.val.condition = some false then
            let v ← conditional hc l.val x.val y.val
            return ternary l q x colon y
              (by simpa [Value.flag] using hg) (by simpa [Value.flag] using ok.1)
              (by simpa [Value.flag] using ok.2) v
          else none
        | _ => none
      else none
    | _ => return ⟨l,stop⟩

private def opHead : List Tok → Option (Op × List Tok)
  | .op o :: more => some (o,more)
  | _ => none

/-- The right operand receives a strictly higher floor. If the next
    operator after the RHS has equal precedence, the child's zero
    decision leaves it for this loop. The length measure never triggers
    a rejection: a continuing step always consumes at least one token. -/
private def extend (d : Decisions) (hc : Capacity cap) (call : Start names cap)
    (hm : m ≤ 8) : (fuel : Nat) → (l : Left names m s ts) → l.rest.length < fuel →
      Option (Done names m s ts)
  | 0, _, impossible => False.elim (Nat.not_lt_zero _ impossible)
  | n+1, l, room => do
    match op : opHead l.rest with
    | none => suffix hc call l (by intro o ys eq; rw [eq] at op; contradiction)
    | some (o,more) =>
      have next : l.rest = .op o :: more := by
        unfold opHead at op
        split at op <;> simp_all
      if zero : d.right o m = 0 then
        suffix hc call l (by
          intro o' ys eq
          rw [next] at eq
          cases eq
          rw [d.level _ _ hm] at zero
          split at zero
          · contradiction
          · omega)
      else
        have hi : m ≤ o.level := by
          rw [d.level _ _ hm] at zero
          split at zero <;> simp_all
        have eq : d.right o m = o.level+1 := by rw [d.level _ _ hm, if_pos hi]
        have small : d.right o m ≤ 8 := by rw [eq]; cases o <;> decide
        let nextR ← call (d.right o m) small l.val.arena more
        let r : Done names (o.level+1) l.val.arena more := eq ▸ nextR
        if ok : l.val.condition = some false ∧ r.val.condition = some false then
          let v ← binary d hc o l.val r.val
          let c := combine l next r hi (by simpa [Value.flag] using ok.1)
            (by simpa [Value.flag] using ok.2) v
          extend d hc call hm n c (by
            change r.rest.length < n
            obtain ⟨xs,h,_⟩ := r.witness
            rw [next,h,List.length_cons,List.length_append] at room
            omega)
        else none

private def atom (hc : Capacity cap) (call : Start names cap) (hm : m ≤ 8)
    (s : State cap) : (ts : List Tok) → Option (Left names m s ts)
  | .lp :: more => do
    let inner ← call 0 (by decide) s more
    match close : inner.rest with
    | .rp :: _ => return group inner close hm
    | _ => none
  | .lit n :: rest => do
    if fits : n < 2^64 then
      let v ← literal hc s n fits
      return ⟨.lit n,v,rest,8,hm,⟨[.lit n],rfl,.lit fits⟩, fun {o} {_} _ => maxLevel o⟩
    else none
  | .id x :: rest => do
    let i := names.idxOf x
    if ok : names[i]? = some x ∧ i < 2^64 then
      let v ← argument hc s i ok.2
      return ⟨.arg i,v,rest,8,hm,⟨[.id x],rfl,.arg ok.1⟩, fun {o} {_} _ => maxLevel o⟩
    else none
  | _ => none

private def expr (d : Decisions) (hc : Capacity cap) (ns : List String) : Nat → Start ns cap
  | 0 => fun _ _ _ _ => none
  | budget+1 => fun _ small initial tokens => do
    let call := expr d hc ns budget
    let first ← atom hc call small initial tokens
    extend d hc call small (first.rest.length+1) first (Nat.lt_succ_self _)

structure Result (cap : Nat) where
  body : Expr
  arena : State cap
  index : UInt32

/-- Parse exactly the tokens between return and the terminating semicolon.
    Input classifications are supplied by the lexer, as for parseExpr.
    Only a complete, word-valued root can be passed to end_function. -/
def parse (d : Decisions) (hc : Capacity cap) (budget : Nat) (s : State cap)
    (names : List String) (tokens : List Tok) : Option (Result cap) := do
  let p ← expr d hc names budget 0 (by decide) (reset s) tokens
  if p.rest = [] ∧ p.val.condition = some false then
    return ⟨p.e,p.val.arena,p.val.index⟩
  else none

/-- A parser certificate connects independent syntax, storage, and the
    visitor's concrete input record at every node. -/
structure Correct (names : List String) (tokens : List Tok) (r : Result cap) : Prop where
  grammar : Parsed names tokens r.body
  valid : Valid r.arena
  footprint : r.arena.used.toNat = nodes r.body
  bounded : nodes r.body ≤ cap
  tree : Describes r.arena r.index.toNat r.body
  traversal : (ArenaC.traverse r.arena r.index.toNat cap).ok = true

variable {d : Decisions} {hc : Capacity cap} {budget : Nat} {r : Result cap}

theorem correct (h : parse d hc budget s names ts = some r) : Correct names ts r := by
  simp only [parse, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, _, h⟩ := h
  split at h
  · next ok =>
      have same : (⟨p.e,p.val.arena,p.val.index⟩ : Result cap) = r := Option.some.inj h
      subst r
      obtain ⟨xs,eq,der⟩ := p.witness
      have : ts = xs := by simpa [ok.1] using eq
      subst xs
      have good := p.val.grows.valid (reset_valid _)
      have size : p.val.arena.used.toNat = nodes p.e := by
        simpa [reset] using p.val.grows.size
      have small := Nat.lt_of_lt_of_le p.val.tree.live good.1
      refine ⟨⟨by simpa [Value.flag] using ok.2,_,der⟩,good,size,
        size ▸ good.1,p.val.tree,?_⟩
      rw [ArenaC.traverse_eq]
      exact walk_complete good p.val.tree.live small
  · contradiction

theorem zero_budget (d : Decisions) (hc : Capacity cap) (s : State cap)
    (names : List String) (ts : List Tok) : parse d hc 0 s names ts = none := rfl

theorem rejects (invalid : ∀ e, Parsed names ts e → cap < nodes e) :
    parse d hc budget s names ts = none := by
  cases eq : parse d hc budget s names ts with
  | none => rfl
  | some out =>
    have cert := correct eq
    exact False.elim ((Nat.not_lt_of_ge cert.bounded) (invalid out.body cert.grammar))


/-- Results of a complete file. Each recorded body keeps the arena
    observed at end_function, before it is reset for the next declaration. -/
structure Output (cap : Nat) where
  name : String
  params : List String
  tokens : List Tok
  result : Result cap

def Output.fn (o : Output cap) : Fn := ⟨o.name,o.params,o.result.body⟩

private structure Params (input : List Tok) where
  names : List String
  rest : List Tok
  witness : ∃ ps, input = ps ++ .rp :: rest ∧ Parameters ps names

private def readParams : Nat → (tokens : List Tok) → Option (Params tokens)
  | n+1, .id ty :: .id x :: .comma :: ts => do
    if ok : ty = "uint64_t" ∧ reservedParam x = false then
      let p ← readParams n ts
      return ⟨x :: p.names,p.rest,by
        obtain ⟨ps,eq,h⟩ := p.witness
        exact ⟨_,by simp [ok.1,eq],.more ok.2 h⟩⟩
    else none
  | _+1, .id ty :: .id x :: .rp :: ts =>
    if ok : ty = "uint64_t" ∧ reservedParam x = false then
      some ⟨[x],ts,⟨_,by rw [ok.1]; rfl,.one ok.2⟩⟩
    else none
  | _, _ => none

private structure Many (cap : Nat) (tokens : List Tok) where
  out : List (Output cap)
  syntaxOK : Definitions tokens (out.map Output.fn)
  bodies : ∀ f ∈ out, Correct f.params f.tokens f.result

/-- Parse only the delimited body. The semicolon and right brace are
    consumed in the declaration step. Each loop iteration resets the
    live prefix while retaining the preceding arena contents. -/
private def readFile (d : Decisions) (hc : Capacity cap) :
    Nat → State cap → (tokens : List Tok) → Option (Many cap tokens)
  | _, _, [] => some ⟨[],.nil,by simp⟩
  | n+1,s,.id ty :: .id name :: .lp :: more => do
    let p ← readParams 16 more
    if ok : ty = "uint64_t" ∧ "cl_".toList.isPrefixOf name.toList = true ∧
        p.names.Nodup ∧ p.names.length ≤ 16 then
      match head : p.rest with
      | .lb :: .id kw :: tail =>
        if ret : kw = "return" then
          let input := tail.takeWhile (· != .semi)
          match endTok : tail.dropWhile (· != .semi) with
          | .semi :: .rb :: rest =>
            match parsed : parse d hc (ParserControl.depth+1) s p.names input with
            | some r =>
              let next ← readFile d hc n r.arena rest
              let f : Output cap := ⟨name,p.names,input,r⟩
              have body := correct parsed
              return ⟨f::next.out, by
                have eq : tail = input ++ .semi :: .rb :: rest := by
                  rw [← endTok]
                  exact List.takeWhile_append_dropWhile.symm
                obtain ⟨ps,params,hp⟩ := p.witness
                have first := Definition.decl ok.2.1 hp ok.2.2.1 ok.2.2.2 body.grammar
                have decls := Definitions.cons first next.syntaxOK
                simp only [ok.1,params,head,ret,eq]
                simpa [f,Output.fn,List.append_assoc] using decls,
                by intro x hx; rcases List.mem_cons.mp hx with rfl | h
                   · exact body
                   · exact next.bodies x h⟩
            | none => none
          | _ => none
        else none
      | _ => none
    else none
  | _,_,_ => none

structure File (cap : Nat) where
  labels : String
  out : List (Output cap)

def File.functions (f : File cap) := f.out.map Output.fn

def checkFile (d : Decisions) (hc : Capacity cap) (s : State cap) (src : String) :
    Option (File cap) := do
  let p ← lexMarked src
  let f ← readFile d hc 128 s p.val.1
  if f.out.length ≠ 0 ∧ f.out.length ≤ 128 ∧ (f.out.map (·.name)).Nodup then
    return ⟨p.val.2,f.out⟩
  else none

/-- All source bytes receive a token marker. The complete sequence of
    declarations and every stored root meet the independent grammars. -/
structure FileCorrect (src : String) (f : File cap) : Prop where
  parsed : ∃ tokens, Marked src tokens f.labels ∧ ParsedProgram tokens f.functions
  coverage : f.labels.utf8ByteSize = src.utf8ByteSize
  bodies : ∀ o ∈ f.out, Correct o.params o.tokens o.result

theorem checkFile_sound {src : String} {f : File cap} (ok : checkFile d hc s src = some f) :
    FileCorrect src f := by
  simp only [checkFile, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨p,_,r,_,h⟩ := ok
  split at h
  · next good =>
      have same : (⟨p.val.2,r.out⟩ : File cap) = f := Option.some.inj h
      subst f
      refine ⟨⟨_, p.property,r.syntaxOK,?_,?_,?_⟩,p.property.byteCoverage,r.bodies⟩
      · have hn : r.out ≠ [] := by simpa using good.1
        simpa [File.functions] using hn
      · simpa [File.functions] using good.2.1
      · simpa [File.functions,Function.comp_def,Output.fn] using good.2.2
  · contradiction

end CLean.NativeParse
