import Flow
import Lean

/- Second reader for the host call projection. It consumes the captured
   source and the actual proposed Flow.Unit, independently of the C token
   count, delimiter links and statement boundaries. The command is an
   elaboration-time consistency check. Flow.sound concerns the resulting
   structured code. The C compiler remains responsible for valid C syntax.

   The profile is lexical, before preprocessing. Only file-scope directives
   are skipped. Includes, macros, indirect calls, callbacks, and the
   nonreturning behavior of reject, exit and _exit are interface assumptions.
   In particular macros must not introduce or hide control transfers. -/
namespace CLean.Flow

namespace Reader

private inductive Item
  | word (text : String)
  | group (opening : Char) (inside : List Item)

private def identifier (s : String) : Bool :=
  !s.isEmpty && (s.front.isAlpha || s.front == '_')

private def callable (s : String) : Bool :=
  identifier s && !["if","for","while","switch","sizeof","return"].contains s

/-- A second parenthesis after a group could invoke a computed or
    parenthesized callee. Permit only a simple cast there. Standard
    integer typedefs must retain their usual meanings in the host ABI. -/
private def castType (inside : List Item) : Bool :=
  let typeNames := ["char","short","int","long","unsigned","signed","float","double",
    "void","_Bool","size_t","ptrdiff_t","intptr_t","uintptr_t","int8_t","int16_t",
    "int32_t","int64_t","uint8_t","uint16_t","uint32_t","uint64_t"]
  let isType := fun s => typeNames.contains s
  (inside.any fun | .word s => isType s | _ => false) &&
    inside.all fun
      | .word s => isType s || ["const","volatile","restrict","*"].contains s
      | _ => false

/-- Collapse literals to opaque atoms and group balanced delimiters into a
    tree. Delimiters in quotes and comments never enter the tree. -/
private def scan (src : String) : Except String (List Item) := do
  let cs := src.toList.toArray
  for i in [:cs.size] do
    let c := cs[i]!
    let d := cs.getD (i+1) '\x00'
    if c == '\x00' || (c == '\\' && (d == '\n' || d == '\r')) || (c == '?' && d == '?') then
      throw "NUL, line splice or trigraph"
  let mut stack : List (Char × List Item) := []
  let mut items := []
  let mut line := true
  let mut tokens := 0
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    i := i + 1
    let d := cs.getD i '\x00'
    if c == '\n' then
      line := true
      continue
    if c == ' ' || c == '\t' || c == '\r' then continue
    if c == '/' && d == '*' then
      i := i + 1
      while i+1 < cs.size && !(cs[i]! == '*' && cs[i+1]! == '/') do
        if cs[i]! == '\n' then line := true
        i := i + 1
      if i+1 ≥ cs.size then throw "unfinished block comment"
      i := i + 2
      continue
    if (c == '/' && d == '/') || (c == '#' && line && stack.isEmpty) then
      while i < cs.size && cs[i]! != '\n' do i := i + 1
      continue
    line := false
    tokens := tokens + 1
    if tokens > 65536 then throw "token limit"
    if c.isAlpha || c == '_' then
      let mut name := String.singleton c
      while i < cs.size && (cs[i]!.isAlphanum || cs[i]! == '_') do
        name := name.push cs[i]!
        i := i + 1
      if name == "typedef" && !stack.isEmpty then throw "block typedef"
      if ["goto","asm","__asm","__asm__","longjmp","setjmp","_longjmp","_setjmp",
          "siglongjmp","sigsetjmp","__builtin_longjmp","__builtin_setjmp",
          "__attribute__","__declspec"].contains name then
        throw ("unsupported transfer or extension " ++ name)
      items := .word name :: items
    else if c == '"' || c == '\'' then
      while i < cs.size && cs[i]! != c do
        if cs[i]! == '\n' then throw "newline in quoted literal"
        i := i + (if cs[i]! == '\\' then 2 else 1)
      if i ≥ cs.size then throw "unfinished quoted literal"
      i := i + 1
      items := .word "" :: items
    else if ['(','[','{'].contains c then
      if stack.length ≥ 96 then throw "delimiter depth"
      stack := (c,items) :: stack
      items := []
    else if [')',']','}'].contains c then
      let (op,prev)::rest := stack | throw "extra close delimiter"
      if c != (if op == '(' then ')' else if op == '[' then ']' else '}') then
        throw "mismatched delimiter"
      items := .group op items.reverse :: prev
      stack := rest
    else
      if c.toNat < 32 || c.toNat ≥ 127 || c == '#' || c == '\\' ||
          (c == '<' && (d == '%' || d == ':')) || (c == ':' && d == '>') ||
          (c == '%' && (d == '>' || d == ':')) then throw "unsupported character or digraph"
      items := .word (String.singleton c) :: items
  unless stack.isEmpty do throw "unclosed delimiter"
  return items.reverse

/-- Process a flattened lexical sequence by descending into each group
    once. Only a name immediately followed by a parenthesis is a call. -/
private def collect (switchBody : Bool) (acc : Array String) :
    Nat → List Item → Except String (Array String)
  | 0, _ => throw "expression depth"
  | depth+1, items => do
    let mut names := acc
    let mut previous := ""
    let mut computed := false
    let mut arrow := false
    let mut member := false
    for token in items do
      match token with
      | .word s =>
        if !switchBody && ["return","break","continue","case","default","else"].contains s then
          throw "unexpected transfer in expression"
        member := arrow || previous == "."
        arrow := previous == "-" && s == ">"
        previous := s
        computed := false
      | .group opener inside =>
        if opener == '(' then
          if computed || member then throw "unsupported indirect or parenthesized call"
          if callable previous then names := names.push previous
        computed := opener == '[' || (opener == '(' &&
          !["if","for","while","switch"].contains previous &&
          (callable previous || !castType inside))
        if let .group '{' _ :: _ := inside then
          if opener == '(' then throw "statement expression"
        names ← collect switchBody names depth inside
        previous := ""
        arrow := false
        member := false
    return names

private def expression (items : List Item) (direct := false) (switchBody := false) :
    Except String Code := do
  if direct then
    if let [.word name, .group '(' args] := items then
      if callable name then
        let nested ← collect false #[] 97 args
        let root := if ["reject","exit","_exit"].contains name then
          Code.seq (.call name) .stop else .call name
        return if nested.isEmpty then root else .seq (.may nested.toList) root
  return .may (← collect switchBody #[] 97 items).toList

private def statement : Nat → List Item → Except String (Code × List Item)
  | 0, _ => throw "statement depth"
  | _+1, [] => throw "missing statement"
  | depth+1, .group '{' children :: rest => do
    let mut body := children
    let mut rev := []
    for _ in [:512] do
      if body.isEmpty then break
      let (code,tail) ← statement depth body
      rev := code :: rev
      body := tail
    unless body.isEmpty do throw "block length"
    return (rev.foldl (fun after cmd => .seq cmd after) (.may []),rest)
  | depth+1, .word "if" :: .group '(' cond :: rest => do
    let (yes,tail) ← statement depth rest
    let (no,tail) ← match tail with
      | .word "else" :: xs => statement depth xs
      | _ => pure (.may [],tail)
    return (.seq (← expression cond) (.either yes no),tail)
  | depth+1, .word "do" :: rest => do
    let (body,tail) ← statement depth rest
    let .word "while" :: .group '(' cond :: .word ";" :: xs := tail | throw "expected while"
    return (.loop (.either body (← expression cond)),xs)
  | depth+1, .word "for" :: .group '(' cond :: rest
  | depth+1, .word "while" :: .group '(' cond :: rest => do
    let (body,tail) ← statement depth rest
    return (.loop (.either (← expression cond) body),tail)
  | _+1, .word "switch" :: .group '(' cond :: .group '{' body :: rest => do
    let effects ← expression body false true
    let exits := Code.either .ret (.either .cut (.may []))
    return (.seq (← expression cond) (.seq effects exits),rest)
  | _+1, items => do
    let (head,tail) := items.span fun
      | .word ";" => false
      | _ => true
    let _::rest := tail | throw "missing semicolon"
    if let _ :: .word ":" :: _ := head then throw "unsupported label"
    match head with
    | .word "return" :: e => return (.seq (← expression e true) .ret,rest)
    | [.word "break"] | [.word "continue"] => return (.cut,rest)
    | .word word :: _ =>
      if ["if","while","do","for","switch","else","case","default"].contains word then
        throw ("malformed control statement " ++ word)
      return (← expression head true,rest)
    | _ => return (← expression head true,rest)

/-- Recognize direct function definitions by declarator and compound
    statement. Other top-level declarations must end with a semicolon. -/
def read (src : String) : Except String Unit := do
  let mut functions : Unit := []
  let mut decl : List Item := []
  let mut aliases : List String := []
  for item in ← scan src do
    match item,decl with
    | .group '{' _, .group '(' params :: .word name :: _ =>
      -- A variably modified parameter may execute a call on entry. This
      -- profile only admits ordinary parameters and simple array bounds.
      for param in params do
        match param with
        | .word _ | .group '[' [] | .group '[' [.word _] => pure ()
        | _ => throw "unsupported parameter declarator"
      unless identifier name do throw "expected direct function"
      if functions.length ≥ 256 then throw "function limit"
      if functions.any (fun f => f.1 == name) then throw ("duplicate function " ++ name)
      let (body,[]) ← statement 96 [item] | throw "incomplete function"
      unless permits (fun f => !aliases.contains f) body do
        throw "typedef used as a callee"
      functions := (name,body) :: functions
      decl := []
    | .group '{' _, _ =>
      -- Never silently skip a function body with an unknown declarator.
      let aggregate := match decl with
        | .word "=" :: _ => true
        | .word tag :: .word kind :: _ =>
            ["struct","union","enum"].contains tag || ["struct","union","enum"].contains kind
        | .word kind :: _ => ["struct","union","enum"].contains kind
        | _ => false
      unless aggregate do throw "unsupported top-level declarator"
      decl := item :: decl
    | .word ";", _ =>
      if decl.any (fun | .word "typedef" => true | _ => false) then
        let .word alias :: spec := decl | throw "expected simple typedef"
        unless identifier alias && spec.all (fun
            | .word s => identifier s || s == "*"
            | .group '{' _ => true
            | _ => false) do throw "unsupported typedef"
        aliases := alias :: aliases
      decl := []
    | _, _ => decl := item :: decl
  unless decl.isEmpty do throw "incomplete declaration"
  if functions.isEmpty then throw "no function definitions"
  return functions.reverse

private def same : Code → Code → Bool
  | .call f, .call g => f == g
  | .may xs, .may ys => xs == ys
  | .seq a b, .seq c d | .either a b, .either c d => same a c && same b d
  | .loop a, .loop b => same a b
  | .ret, .ret | .stop, .stop | .cut, .cut => true
  | _, _ => false

def compare (src : String) (proposal : Unit) : Except String _root_.Unit := do
  let actual ← read src
  unless actual.length == proposal.length do throw "wrong number of function definitions"
  for (f,a) in actual, (g,b) in proposal do
    unless f == g do throw ("expected " ++ f ++ ", found " ++ g)
    unless same a b do throw ("wrong control tree for " ++ f)

end Reader

open Lean Elab Command in
def replay (source : String) (proposal : Unit) : CommandElabM _root_.Unit := do
  if let .error why := Reader.compare source proposal then
    throwError "flow replay: {why}"

end CLean.Flow
