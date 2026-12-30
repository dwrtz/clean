import Graph
namespace CLean.Graph
open Numeric
open Numeric.C (Code scope loop)

namespace Source

def atCell (plane : Nat) (pos : Position) :=
  let r := match pos with
    | .north => "(r ? r - 1 : 0)"
    | .south => "(r + 1 < R ? r + 1 : r)"
    | _ => "r"
  let j := match pos with
    | .west => "(x ? x - 1 : 0)"
    | .east => "(x + 1 < N ? x + 1 : x)"
    | .half => "(x / 2)"
    | .halfNext => "(x / 2 < (N - 1) / 2 ? x / 2 + 1 : x / 2)"
    | _ => "x"
  "v->image[(" ++ toString plane ++ " * R + " ++ r ++ ") * N + " ++ j ++ "]"

def ref (byCell : Bool) (x : String) (i : Nat) :=
  if byCell then "buf[" ++ x ++ "][" ++ toString i ++ "]"
  else "buf[" ++ toString i ++ "][" ++ x ++ "]"

def assign (byCell : Bool) (id : Nat) (op : Op) :=
  let get := ref byCell "x"
  let dst := get id ++ " = "
  let store := fun v => [dst ++ v ++ ";"]
  match op with
  | .input b p => store (atCell b p)
  | .width => store "(float)N"
  | .odd => store "(float)(x % 2)"
  | .literal k => store (toString k ++ ".0f")
  | .unary f a =>
    let fn := match f with
      | .neg => "-" | .abs => "fabsf" | .exp => "expf" | .sqrt => "sqrtf"
    store (fn ++ "(" ++ get a ++ ")")
  | .binary f a b =>
    let l := get a
    let r := get b
    match f with
    | .max => store ("fmaxf(" ++ l ++ ", " ++ r ++ ")")
    | .min => store ("fminf(" ++ l ++ ", " ++ r ++ ")")
    | _ =>
      let tok := match f with
        | .add => " + " | .sub => " - " | .mul => " * " | _ => " / "
      store (l ++ tok ++ r)
  | .dense | .sparse =>
    let sparse := op == Op.sparse
    let lo := if sparse then "v->offset[x]" else "0"
    let hi := if sparse then "v->offset[x + 1]" else "K"
    let j := if sparse then "v->index[z]" else "z"
    let value := if sparse then "v->values[z]" else "v->rhs[x * K + z]"
    scope "" (["float acc = 0;"] ++
      loop "z" lo hi ["acc = acc + v->lhs[r * K + " ++ j ++ "] * " ++ value ++ ";"] ++
      store "acc")

def tiled (a : Arm) (x n : String) (body : Code) :=
  let (t,u) := a.tiles
  if t == 0 then loop x "0" n body else
    Numeric.C.strip "base" "limit" n t (
      scope ("for (size_t inner = base; inner < limit; inner += " ++ toString u ++ ")")
       (["size_t end = limit - inner < " ++ toString u ++ " ? limit : inner + " ++ toString u ++ ";"] ++ loop x "inner" "end" body))

def lower (a : Arm) (byCell : Bool) (start : Nat) : List Group → Code
  | [] => []
  | .point ops :: rest =>
    let body := ops.zipIdx.flatMap fun (op,i) => assign byCell (start+i) op
    tiled a "x" "N" body ++ lower a byCell (start+ops.length) rest
  | .barrier f i :: rest =>
    let read := ref byCell "j" i
    let (init,lo,update) := match f with
      | .sum => ("0","0","acc + " ++ read)
      | .max => (ref byCell "0" i,"1","fmaxf(acc, " ++ read ++ ")")
    scope "" (["float acc = " ++ init ++ ";"] ++
       loop "j" lo "N" ["acc = " ++ update ++ ";"] ++
       loop "x" "0" "N" [ref byCell "x" start ++ " = acc;"]) ++
       lower a byCell (start+1) rest

def graphRows (g : DAG) (a : Arm) (lo hi : String) :=
  let byCell := match a with | .rows _ layout _ _ _ => layout | _ => false
  let storage := if byCell then "float buf[512][" ++ toString g.nodes.length ++ "];"
                 else "float buf[" ++ toString g.nodes.length ++ "][512];"
  let publish := g.results.zipIdx.map fun (i,b) =>
    "out[(" ++ toString b ++ " * R + r) * N + x] = " ++ ref byCell "x" i ++ ";"
  loop "r" lo hi ([storage] ++ lower a byCell 0 (group a.fuse g.nodes) ++
    loop "x" "0" "N" publish)

def depthBody (s : Numeric.Spec) :=
  let read := fun sym us => sym ++ "[" ++ Numeric.C.access s us "i1" "i2" ++ "]"
  let left := read "a" s.a
  let right := read "b" s.b
  let squared := s.mode == .squared
  let product := fun half =>
    let pick := fun arg => "vget_" ++ half ++ "_u8(" ++ arg ++ ")"
    let l := pick (if squared then "diff" else "u")
    let r := pick (if squared then "diff" else "v")
    "acc += vaddlvq_u16(vmull_u8(" ++ l ++ ", " ++ r ++ "));"
  ["uint32_t acc = 0;","size_t i2 = 0;"] ++
  scope "for (; d[2] - i2 >= 16; i2 += 16)"
    (["uint8x16_t u = vld1q_u8(&" ++ left ++ ");",
      "uint8x16_t v = vld1q_u8(&" ++ right ++ ");"] ++
      (if squared then ["uint8x16_t diff = vabdq_u8(u, v);"] else []) ++
      [product "low",product "high"]) ++
  scope "for (; i2 < d[2]; ++i2)" (Numeric.C.scalar s.mode "acc" left right) ++
  ["out[i0 * d[1] + i1] = acc;"]

def rows (s : Spec) (a : Arm) (lo hi : String) :=
  match s with
  | .graph g => graphRows g a lo hi
  | .metric t =>
    match a with
    | .panel => Numeric.C.blocked t (panel t)
    | .depth .. => loop "i0" lo hi (tiled a "i1" "d[1]" (depthBody t))
    | _ => Numeric.C.nest t.outputs (Numeric.C.one t (base t))

def headers : Spec → Code
  | .graph _ =>
    ["#include <stddef.h>", "#include <stdint.h>", "#include <math.h>",
     "#ifdef __FAST_MATH__", "#error strict floating point required", "#endif",
     "typedef struct {","    size_t rows, cols, depth;",
     "    const float *image, *lhs, *rhs, *values;",
     "    const size_t *offset, *index;","} CleanView;"]
  | .metric _ => ["#include <stddef.h>", "#include <stdint.h>", "#include <arm_neon.h>"]

def signature : Spec → String
  | .graph _ => "const CleanView *v, float *restrict out"
  | .metric _ => "const size_t *d, const size_t *s, const uint8_t *a, const uint8_t *b, uint32_t *out"

def sizes : Spec → Code
  | .graph _ =>
    ["const size_t R = v->rows, N = v->cols, K = v->depth;",
     "(void)R; (void)K;"]
  | .metric _ => ["(void)s;"]

def strict : Spec → Code
  | .graph _ => ["#pragma clang fp contract(off) reassociate(off)"]
  | .metric _ => []

def extent (s : Spec) (axis : Axis) :=
  match s,axis with
  | .graph _, .rows => "R" | .graph _, .cols => "N" | .graph _, .depth => "K"
  | .metric _, .rows => "d[0]" | .metric _, .cols => "d[1]" | .metric _, .depth => "d[2]"

def context : Spec → Code
  | .graph _ => ["const CleanView *v = t->v;","float *out = t->out;"]
  | .metric _ =>
    ["const size_t *d = t->d, *s = t->s;", "const uint8_t *a = t->a, *b = t->b;",
     "uint32_t *out = t->out;"]

def worker (s : Spec) (a : Arm) (name : String) :=
  if !a.parallel then [] else
    let field := match s with
      | .graph _ => "const CleanView *v; float *out;"
      | .metric _ => "const size_t *d, *s; const uint8_t *a, *b; uint32_t *out;"
    ["typedef struct { " ++ field ++ " size_t first, last; } " ++ name ++ "_job;"] ++
    scope ("static void *" ++ name ++ "(void *arg)")
      (strict s ++
       [name ++ "_job *t = arg;"] ++ context s ++ sizes s ++
       rows s a "t->first" "t->last" ++ ["return NULL;"])

def run (s : Spec) (a : Arm) (name : String) :=
  let r := extent s .rows
  if !a.parallel then rows s a "0" r else
    let args := match s with | .graph _ => "v, out, " | .metric _ => "d, s, a, b, out, "
    ["size_t cut = " ++ r ++ " / 2;",
     name ++ "_job left = {" ++ args ++ "0, cut};",
     name ++ "_job right = {" ++ args ++ "cut, " ++ r ++ "};",
     "pthread_t thread;",
     "int launched = cut && !pthread_create(&thread, NULL, " ++ name ++ ", &right);",
     name ++ "(&left);",
     "if (!launched) " ++ name ++ "(&right);",
     "else if (pthread_join(thread, NULL)) abort();"]

def lines (s : Spec) (p : Plan) :=
  let (helpers,body) := match p with
    | .one a => (worker s a "cl_rows",run s a "cl_rows")
    | .switchOn axis cut a b =>
      (worker s a "cl_small" ++ worker s b "cl_large",
       scope ("if (" ++ extent s axis ++ " < " ++ toString cut ++ ")") (run s a "cl_small") ++
       scope "else" (run s b "cl_large"))
  let exit := match s with
    | .graph _ => ["if (!R || !N) return;"]
    | _ => []
  headers s ++ (if helpers.isEmpty then [] else ["#include <pthread.h>","#include <stdlib.h>"]) ++
    helpers ++ scope ("static inline void compute(" ++ signature s ++ ")")
    (strict s ++ sizes s ++ exit ++ body) ++ [""]

def render (s : Spec) (p : Plan) :=
  match s,p with
  | .metric t, .one .plain => Numeric.C.original t
  | _,_ => String.intercalate "\n" (lines s p)

def original : Spec → String
  | .metric t => Numeric.C.original t
  | .graph g => render (.graph g) (.one .plain)

end Source

def Initial (s : Spec) (src : String) := s.valid ∧ src = Source.original s

def Contract (s : Spec) (src dst : String) :=
  Initial s src ∧ Safe s .plain ∧ ∃ p, admissible s p ∧ dst = Source.render s p ∧
    ∀ r n k, Safe s (choose p r n k)

theorem certify (s : Spec) (src dst : String) (p : Plan) (ini : Initial s src)
    (steps : admissible s p) (bytes : dst = Source.render s p) :
    Contract s src dst :=
  ⟨ini,armSafe s .plain ini.1 (by cases s <;> rfl),p,steps,bytes,
   fun r n k => armSafe s _ ini.1 (branch s p steps r n k)⟩

end CLean.Graph
