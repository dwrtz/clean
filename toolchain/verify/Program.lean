import Parse

namespace CLean

/-!
The checked translation unit starts after the required stdint header. The
lexer supplies identifiers with the restricted ASCII spelling and length.
The grammar below fixes the complete declaration syntax and the scope in
which each return expression must parse.
-/

/-- The type name and all C17 keywords expressible in lowercase ASCII. -/
def reservedParam (s : String) : Bool :=
  "__".toList.isPrefixOf s.toList ||
  ["uint64_t", "auto", "break", "case", "char", "const", "continue", "default",
   "do", "double", "else", "enum", "extern", "float", "for", "goto", "if",
   "inline", "int", "long", "register", "restrict", "return", "short", "signed",
   "sizeof", "static", "struct", "switch", "typedef", "union", "unsigned",
   "void", "volatile", "while"].contains s

inductive Parameters : List Tok → List String → Prop where
  | one {s} (valid : reservedParam s = false) :
      Parameters [.id "uint64_t", .id s] [s]
  | more {s ts ns} (valid : reservedParam s = false) (tail : Parameters ts ns) :
      Parameters (.id "uint64_t" :: .id s :: .comma :: ts) (s :: ns)

inductive Definition : List Tok → Fn → Prop where
  | decl {s ps ns xs e}
      (name : "cl_".toList.isPrefixOf s.toList = true) (args : Parameters ps ns)
      (distinct : ns.Nodup) (arity : ns.length ≤ 16) (body : Parsed ns xs e) :
      Definition ([.id "uint64_t", .id s, .lp] ++ ps ++ [.rp, .lb, .id "return"] ++
        xs ++ [.semi, .rb]) ⟨s, ns, e⟩

inductive Definitions : List Tok → List Fn → Prop where
  | nil : Definitions [] []
  | cons {xs ys f fs} (head : Definition xs f) (tail : Definitions ys fs) :
      Definitions (xs ++ ys) (f :: fs)

structure ParsedProgram (ts : List Tok) (fs : List Fn) : Prop where
  decls : Definitions ts fs
  nonempty : fs ≠ []
  bounded : fs.length ≤ 128
  distinct : (fs.map Fn.name).Nodup

private structure BeforeBody (ts : List Tok) where
  ns : List String
  rest : List Tok
  witness : ∃ ps, ts = ps ++ .rp :: rest ∧ Parameters ps ns

private def readParams : Nat → (ts : List Tok) → Option (BeforeBody ts)
  | fuel+1, .id ty :: .id s :: .rp :: rest => do
    if h : ty = "uint64_t" ∧ reservedParam s = false then
      some ⟨[s], rest, ⟨_, by rw [h.1]; rfl, .one h.2⟩⟩
    else none
  | fuel+1, .id ty :: .id s :: .comma :: more => do
    if h : ty = "uint64_t" ∧ reservedParam s = false then
      let tail ← readParams fuel more
      some ⟨s :: tail.ns, tail.rest, by
        obtain ⟨ps, eq, d⟩ := tail.witness
        exact ⟨_, by simp [h.1, eq], .more h.2 d⟩⟩
    else none
  | _, _ => none

private structure Declared (ts : List Tok) where
  fn : Fn
  rest : List Tok
  witness : ∃ xs, ts = xs ++ rest ∧ Definition xs fn

private def readDecl : (ts : List Tok) → Option (Declared ts)
  | .id ty :: .id s :: .lp :: more => do
    let params ← readParams 16 more
    if h : ty = "uint64_t" ∧ "cl_".toList.isPrefixOf s.toList = true ∧
        params.ns.Nodup ∧ params.ns.length ≤ 16 then
      match hdr : params.rest with
      | .lb :: .id kw :: body =>
        let xs := body.takeWhile (· != .semi)
        match suf : body.dropWhile (· != .semi) with
        | .semi :: .rb :: tail =>
          if ret : kw = "return" then
            match parsed : parseExpr params.ns xs with
            | some e =>
              some ⟨⟨s, params.ns, e⟩, tail, by
                have d := parseExpr_sound parsed
                have eq : body = xs ++ .semi :: .rb :: tail :=
                  by rw [← suf]; exact List.takeWhile_append_dropWhile.symm
                obtain ⟨ps, pfx, args⟩ := params.witness
                exact ⟨_, by simp [h.1, pfx, hdr, ret, eq, List.append_assoc],
                  .decl h.2.1 args h.2.2.1 h.2.2.2 d⟩⟩
            | none => none
          else none
        | _ => none
      | _ => none
    else none
  | _ => none

private def readDefs : Nat → (ts : List Tok) → Option { fs // Definitions ts fs }
  | _, [] => some ⟨[], .nil⟩
  | 0, _ :: _ => none
  | n+1, t :: ts => do
    let f ← readDecl (t :: ts)
    let rest ← readDefs n f.rest
    some ⟨f.fn :: rest.val, by
      obtain ⟨xs, eq, first⟩ := f.witness
      exact Eq.mpr (congrArg (fun zs => Definitions zs (f.fn :: rest.val)) eq)
        (Definitions.cons first rest.property)⟩

def parseProgram (ts : List Tok) : Option (List Fn) :=
  match readDefs 128 ts with
  | none => none
  | some fs =>
    if fs.val ≠ [] ∧ fs.val.length ≤ 128 ∧ (fs.val.map Fn.name).Nodup then
      some fs.val
    else none

theorem parseProgram_sound {ts fs} (h : parseProgram ts = some fs) : ParsedProgram ts fs := by
  unfold parseProgram at h
  split at h
  · contradiction
  next result _ =>
    split at h
    · next ok =>
        rw [← Option.some.inj h]
        exact ⟨result.property, ok.1, ok.2.1, ok.2.2⟩
    · contradiction

end CLean
