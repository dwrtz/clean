import Cursor
import Progress
import Lex

/-!
The native control profile records each operation's C spelling and its
possible effects on the source position. Branch choices overapproximate
the token tests. Every successful native advance or literal match executes
the corresponding positive-width primitive. Other actions may reject,
but are assumed to return with the input unchanged on success.
-/
namespace CLean.ParserControl
open Progress

structure Fragment where
  c : String
  move : Stmt

def seq (a b : Fragment) : Fragment := ⟨a.c ++ b.c, .seq a.move b.move⟩

/-- The end test of a loop may consume whitespace even when it exits.
    Move that scan before the loop and after every taken iteration. -/
def repeated (intro : String) (test : Stmt) (body : Fragment) (close : String) : Fragment :=
  ⟨intro ++ body.c ++ close, .seq test (.loop (.seq body.move test))⟩

def oneOrMore (intro : String) (body : Fragment) (test : String) : Fragment :=
  ⟨intro ++ body.c ++ test, .seq body.move (.loop body.move)⟩

def choose (test : String) (first : Fragment) (other : String) (second : Fragment) : Fragment :=
  ⟨test ++ first.c ++ other ++ second.c, .alt first.move second.move⟩

def byte (width : Nat) (tag : String) : Fragment :=
  ⟨"consume(s," ++ toString width ++ "," ++ tag ++ ");", .eat width⟩

def operator (wide narrow : Nat) : Fragment :=
  ⟨"consume(s,op>=256 ? " ++ toString wide ++ " : " ++ toString narrow ++ ",'O');",
    .alt (.eat wide) (.eat narrow)⟩

def whitespace := byte 1 "'W'"
def spaces := Stmt.loop whitespace.move
def punctuation := byte 1 "'P'"
def required := Stmt.seq spaces punctuation.move

def identifier := oneOrMore
  "    do {\n        if (!cl_put(&out,n,(char)current(s))) bad(s,\"identifier too long\");\n        "
  (byte 1 "n ? '.' : 'I'")
  "\n        ++n;\n    } while (cl_letter(current(s)) || cl_digit(current(s)));\n"
def name := Stmt.seq spaces identifier.move

def digits := oneOrMore
  r#"    do {
        unsigned d=current(s)-'0';
        if (!cl_fits(value,d)) bad(s,"literal exceeds uint64_t");
        value=cl_push(value,d);
        "# (byte 1 "tag") "\n        tag='.';\n    } while (cl_digit(current(s)));\n"

def suffix (count : Nat) : Fragment :=
  ⟨"    if (!cl_match(&s->in,\"ULL\"," ++ toString count ++
    ")) bad(s,\"expected unsigned ULL suffix\");\n    mark(s->tokens," ++ toString count ++ ",'.');\n",
    .eat count⟩

def number := seq digits (suffix 3)
def depth := 64

def scanner : String :=
  "#ifndef CLEAN_PARSER_H\n#define CLEAN_PARSER_H\nenum { MAX_DEPTH=" ++ toString depth ++ r#" };

static unsigned current(Parser *s) {
    unsigned c=cl_read(&s->in,0);
    if (!c && s->in.pos<s->in.size) bad(s,"embedded NUL");
    return c;
}

static void consume(Parser *s,size_t count,int tag) {
    if (!cl_advance(&s->in,count)) bad(s,"input exhausted");
    mark(s->tokens,count,tag);
}

static unsigned peek(Parser *s) {
    while (cl_space(current(s))) "# ++ whitespace.c ++ r#"
    return current(s);
}

static int take(Parser *s,unsigned ch) {
    if (peek(s)!=ch) return 0;
    "# ++ punctuation.c ++ r#"
    return 1;
}

static void need(Parser *s,unsigned ch) {
    if (!take(s,ch)) bad(s,"missing punctuation");
}

static struct cl_name ident(Parser *s) {
    if (!cl_letter(peek(s))) bad(s,"expected lowercase identifier");
    struct cl_name out={0};
    uint32_t n=0;
"# ++ identifier.c ++ r#"    return out;
}

static void word(Parser *s,const char *str) {
    struct cl_name id=ident(s);
    if (strcmp(id.text,str)) bad(s,"expected uint64_t function with one return expression");
}

static uint32_t number(Parser *s) {
    if (current(s)=='0' && cl_digit(cl_read(&s->in,1))) bad(s,"octal is not supported");
    uint64_t value=0;
    int tag='L';
"# ++ number.c ++ "    return node(s,(struct cl_record){.op=NUM,.value=value});\n}\n\n"

/-- Recursive edges always use the checked child budget. -/
def invoke (lhs floor : String) : Fragment :=
  ⟨"        " ++ lhs ++ "=expr(s," ++ floor ++ ",child);\n", .call⟩

def need (ch : Char) : Fragment :=
  ⟨"        need(s,'" ++ String.singleton ch ++ "');\n", required⟩

def atom : Fragment :=
  let group := seq (invoke "v" "0") (need ')')
  let value := choose "    } else if (cl_digit(peek(s))) {\n"
    ⟨"        v=number(s);\n", number.move⟩ "    } else {\n"
    ⟨"        v=argument(s,ident(s));\n    }\n", name⟩
  let a := choose "    if (take(s,'(')) {\n" ⟨group.c, .seq punctuation.move group.move⟩ ""
    ⟨value.c, .seq spaces value.move⟩
  ⟨a.c, .seq spaces a.move⟩

def binary : Fragment :=
  let eat := operator 2 1
  let rhs := invoke "uint32_t rhs" "right"
  repeated r#"    for (;;) {
        unsigned c=peek(s);
        if (!c) break;
        unsigned next=cl_read(&s->in,1);
        if ((c=='+' || c=='-') && next==c) bad(s,"side effects are forbidden");
        unsigned op=(unsigned)cl_op(c,next);
        unsigned precedence=(unsigned)cl_prec(op);
        unsigned right=(unsigned)cl_bind(precedence,min);
        if (!right) break;
        "# spaces (seq ⟨eat.c ++ "\n", eat.move⟩ rhs)
    r#"        if (condition(s,v) || condition(s,rhs)) bad(s,"comparisons may only guard a conditional");
        v=node(s,(struct cl_record){.op=(uint16_t)op,.condition=(uint8_t)cl_test(precedence),
                                    .arity=2,.x=v,.y=rhs});
    }
"#

def conditional : Fragment :=
  let arms := seq (invoke "uint32_t yes" "0") (seq (need ':') (invoke "uint32_t no" "0"))
  let text := r#"    if (min==0 && take(s,'?')) {
        if (!condition(s,v)) bad(s,"expected comparison before '?'");
"# ++ arms.c ++ r#"        if (condition(s,yes) || condition(s,no)) bad(s,"expected two uint64_t branches");
        v=node(s,(struct cl_record){.op='?',.arity=3,.x=v,.y=yes,.z=no});
    }
"#
  ⟨text, .seq spaces (.alt (.seq punctuation.move arms.move) .nop)⟩

def expression := seq atom (seq binary conditional)

def exprC : String :=
  r#"static uint32_t expr(Parser *s,unsigned min,unsigned budget) {
    if (!budget) bad(s,"expression nesting limit");
    unsigned child=(unsigned)cl_fuel(budget);
    uint32_t v;
"# ++ expression.c ++ "    return v;\n}\n\n"

def params : Fragment :=
  let pair := Stmt.seq name name
  ⟨r#"        do {
            word(s,"uint64_t");
            declare(s,out,ident(s));
        } while (take(s,','));
"#, .seq pair (.seq spaces (.loop (.seq punctuation.move (.seq pair spaces))))⟩

def declaration : Fragment :=
  let before := seq (need '(') (seq params (seq (need ')') (need '{')))
  let after := seq (need ';') (need '}')
  let text := r#"        word(s,"uint64_t");
        struct cl_name fn=ident(s);
        begin_function(s,out,audit,fn.text);
"# ++ before.c ++ r#"        word(s,"return");
        uint32_t body=expr(s,0,MAX_DEPTH+1);
        if (condition(s,body)) bad(s,"expected uint64_t result");
"# ++ after.c ++ "        end_function(s,out,fn.text,body);\n"
  ⟨text, .seq name (.seq name (.seq before.move (.seq name (.seq .call after.move))))⟩

def program : Fragment :=
  let defs := repeated "    while (peek(s)) {\n" spaces declaration "    }\n"
  let text := r##"static void program(Parser *s,struct outputs *out,struct audits *audit) {
    static const char header[]="#include <stdint.h>\n";
    if (!cl_match(&s->in,header,sizeof header-1))
        reject("expected only #include <stdint.h> on the first line");
    mark(s->tokens,sizeof header-1,'H');
    preamble(out,header);
"## ++ defs.c ++ "    if (!audit->count) reject(\"empty checked source\");\n}\n#endif\n"
  ⟨text, .seq (.eat header.length) defs.move⟩

def source : String := scanner ++ exprC ++ program.c

theorem safe : program.move.safe = true ∧ expression.move.safe = true ∧
    0 < expression.move.minimum := by decide

/-- All loops in a program, including ones inside a branch or another loop. -/
inductive Loop (body : Stmt) : Stmt → Prop where
  | here : Loop body (.loop body)
  | nested {p} : Loop body p → Loop body (.loop p)
  | seqL {p q} : Loop body p → Loop body (.seq p q)
  | seqR {p q} : Loop body q → Loop body (.seq p q)
  | altL {p q} : Loop body p → Loop body (.alt p q)
  | altR {p q} : Loop body q → Loop body (.alt p q)

theorem Loop.checked {body code : Stmt} (site : Loop body code) (hs : code.safe = true) :
    (Stmt.loop body).safe = true := by
  induction site with
  | here => exact hs
  | nested _ ih | seqL _ ih | altL _ ih => exact ih (Bool.and_eq_true_iff.mp hs).1
  | seqR _ ih | altR _ ih => exact ih (Bool.and_eq_true_iff.mp hs).2

def InParser (body : Stmt) := Loop body program.move ∨ Loop body expression.move

theorem positive {p : Stmt} (site : InParser p) : (Stmt.loop p).safe = true := by
  rcases site with h | h
  · exact h.checked safe.1
  · exact h.checked safe.2.1

theorem iteration_bound {p : Stmt} {size fuel pos last n : Nat}
    (site : InParser p) (steps : Trips size expression.move fuel p pos last n) :
    pos + n * p.minimum ≤ last ∧ last ≤ size ∧ n ≤ size - pos :=
  prefix_bound (positive site) steps

theorem expr_progress {o : Oracle} {size fuel pos last : Nat}
    (h : run o size expression.move fuel .call pos = some last) :
    pos < last ∧ last ≤ size := call_progress safe.2.2 h

/-- A successful bounded cursor primitive really implements an eat step
    of the same width in the control semantics, without modular wrap. -/
def Step (s t : Cursor.State) (count : UInt64) : Prop :=
  ∀ fuel, run (fun _ => true) s.size.toNat expression.move fuel (.eat count.toNat)
    s.pos.toNat = some t.pos.toNat

theorem advance_step (s : Cursor.State) (n : UInt64) (t : Cursor.State)
    (ok : Cursor.advance s n = (true, t)) : Step s t n := by
  rcases Cursor.advance_safe s n with ⟨_, h⟩ | ⟨⟨pos, room⟩, eq, h⟩
  · rw [h] at ok; cases ok
  · rw [h] at ok
    cases ok
    intro fuel
    rw [run_eat, if_pos ⟨rfl, pos, room⟩]
    exact congrArg some eq.symm

theorem literal_step (s : Cursor.State) (n : UInt64) (text : Cursor.Literal n) (t : Cursor.State)
    (ok : Cursor.matchesAt s n text = some (true, t)) : Step s t n := by
  rcases Cursor.match_safe s n text with ⟨_, h⟩ | ⟨⟨pos, room⟩, _, eq, h⟩
  · rw [h] at ok; cases ok
  · rw [h] at ok
    cases ok
    intro fuel
    rw [run_eat, if_pos ⟨rfl, pos, room⟩]
    exact congrArg some eq.symm

/-- current rejects a zero in a live slot. Only an exhausted valid
    cursor can therefore cause the declaration loop to finish normally. -/
def current (s : Cursor.State) : Option UInt8 := do
  let b ← Cursor.read s 0
  if b = 0 ∧ s.pos.toNat < s.size.toNat then none else some b

theorem eof (s : Cursor.State) (valid : s.pos.toNat ≤ s.size.toNat) :
    current s = some 0 ↔ s.pos = s.size := by
  rcases Cursor.read_safe s 0 with ⟨endPos, eq⟩ | ⟨j, idx, _, eq⟩
  · simp only [UInt64.toNat_zero, Nat.add_zero] at endPos
    have same : s.pos = s.size := UInt64.toNat_inj.mp (by omega)
    simp [current, eq, same]
  · have live : s.pos.toNat < s.size.toNat := by omega
    have diff : s.pos ≠ s.size := fun h => by simp [h] at live
    by_cases zero : s.data j = 0 <;> simp [current, eq, live, zero, diff]

structure Certified (cursor parser : String) : Prop where
  input : Cursor.Certified cursor
  control : parser = source
  checked : program.move.safe = true ∧ expression.move.safe = true ∧ 0 < expression.move.minimum
  reads : ∀ (s : Cursor.State), s.pos.toNat ≤ s.size.toNat → (current s = some 0 ↔ s.pos = s.size)
  moves : ∀ s n t, Cursor.advance s n = (true, t) → Step s t n
  literals : ∀ s n text t, Cursor.matchesAt s n text = some (true, t) → Step s t n
  iterations : ∀ p size fuel pos last n, InParser p →
    Trips size expression.move fuel p pos last n →
    pos + n * p.minimum ≤ last ∧ last ≤ size ∧ n ≤ size - pos
  calls : ∀ o size fuel pos last,
    run o size expression.move fuel .call pos = some last → pos < last ∧ last ≤ size
  file : ∀ o size last, run o size expression.move (depth+1) program.move 0 = some last →
    program.move.minimum ≤ last ∧ last ≤ size

theorem certify {cursor parser : String} (hc : cursor = Cursor.source)
    (hp : parser = source) : Certified cursor parser where
  input := hc.symm ▸ Cursor.certified
  control := hp
  checked := safe
  reads := eof
  moves := advance_step
  literals := literal_step
  iterations _ _ _ _ _ _ := iteration_bound
  calls _ _ _ _ _ := expr_progress
  file _ _ _ ok := by simpa only [Nat.zero_add] using run_bound ok

end CLean.ParserControl
