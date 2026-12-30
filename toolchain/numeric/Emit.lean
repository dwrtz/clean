import Plan
namespace CLean.Numeric.C
open CLean.Numeric

abbrev Code := List String

def scope (start : String) (body : Code) : Code :=
  (start ++ " {") :: body.map ("    " ++ ·) ++ ["}"]

def loop (var lo hi : String) (body : Code) := scope
  ("for (size_t " ++ var ++ " = " ++ lo ++ "; " ++ var ++ " < " ++ hi ++ "; ++" ++ var ++ ")") body

def ix (i : Nat) := "i" ++ toString i
def dim (i : Nat) := "d[" ++ toString i ++ "]"
def nest (xs : List Nat) (body : Code) := xs.foldr (fun i => loop (ix i) "0" (dim i)) body
def fp (s : Spec) := s.mode == .binary32
def inputTy (s : Spec) := if fp s then "float" else "uint8_t"
def outTy (s : Spec) := if fp s then "float" else "uint32_t"

def access (s : Spec) (us : List Use) (x k : String) :=
  String.intercalate " + " (us.map fun u =>
    let v := if u.axis = s.x then x else if u.axis = s.k then k else ix u.axis
    let coord := if u.reverse then "(" ++ dim u.axis ++ " - 1 - " ++ v ++ ")" else v
    if u.stride = 0 then coord else coord ++ " * s[" ++ toString (u.stride-1) ++ "]")

def offset (s : Spec) (x : String) :=
  s.outer.foldr (fun i (rest : String × String) =>
    (ix i ++ " * (" ++ rest.2 ++ ") + " ++ rest.1,dim i ++ " * " ++ rest.2)) (x, dim s.x)
  |>.1

def panel (x k : String) := "panel[" ++ k ++ " - kb][" ++ x ++ " - xb]"

def value (s : Spec) (q : Plan) (left : Bool) (x k : String) :=
  if left then "a[" ++ access s s.a x k ++ "]"
  else if q.pack then panel x k else "b[" ++ access s s.b x k ++ "]"

def scalar (mode : Mode) (acc a b : String) : Code :=
  match mode with
  | .dot => [acc ++ " += (uint32_t)" ++ a ++ " * (uint32_t)" ++ b ++ ";"]
  | .squared => ["int32_t diff = (int32_t)" ++ a ++ " - (int32_t)" ++ b ++ ";",
                 acc ++ " += (uint32_t)(diff * diff);"]
  | .binary32 => [acc ++ " = " ++ acc ++ " + " ++ a ++ " * " ++ b ++ ";"]

def reduction (q : Plan) (body : Code) := if q.block = 0 then nest q.sums body else body
def first (q : Plan) := if q.block = 0 then "0" else "kb"
def last (s : Spec) (q : Plan) := if q.block = 0 then dim s.k else "ke"

def one (s : Spec) (q : Plan) :=
  let x := ix s.x
  let k := ix s.k
  let dst := "out[" ++ offset s x ++ "]"
  [outTy s ++ " acc = " ++ (if q.block = 0 then "0" else dst) ++ ";"] ++
  reduction q (loop k (first q) (last s q)
    (scalar s.mode "acc" (value s q true x k) (value s q false x k))) ++
  [dst ++ " = acc;"]

def prologue (s : Spec) (simd : Bool) (body : Code) :=
  let ty := inputTy s
  let headers := ["#include <stddef.h>", "#include <stdint.h>"] ++
    (if simd then ["#include <arm_neon.h>"] else []) ++
    (if fp s then ["#ifdef __FAST_MATH__", "#error strict floating point required", "#endif"] else [])
  let rounding := if fp s then ["#pragma clang fp contract(off) reassociate(off)"] else []
  String.intercalate "\n" (headers ++ ["",
    "static inline void compute(const size_t *restrict d, const size_t *restrict s,",
    "        const " ++ ty ++ " *restrict a, const " ++ ty ++ " *restrict b,"] ++
    scope ("        " ++ outTy s ++ " *restrict out)") (rounding ++ ("(void)s;" :: body)) ++ [""])

def original (s : Spec) := prologue s false (nest s.outputs (one s (base s)))

def vecTy (s : Spec) (q : Plan) :=
  if !q.simd then inputTy s else if fp s then "float32x4_t" else "uint8x8_t"

def groups (s : Spec) (q : Plan) := if q.simd then q.width / lanes s else q.width
def slots (s : Spec) (q : Plan) (body : Code) :=
  ["#pragma clang loop unroll(full)"] ++ loop "g" "0" (toString (groups s q)) body

def row (s : Spec) (q : Plan) :=
  "(" ++ ix s.x ++ " + g" ++
    (if q.simd then " * " ++ toString (lanes s) else "") ++ ")"

def source (s : Spec) (q : Plan) (left : Bool) (k : String) :=
  let cell := value s q left (row s q) k
  let same := broadcast s.x (if left then s.a else s.b) && (left || !q.pack)
  if !q.simd then cell else
    let op := if fp s then (if same then "vdupq_n_f32(" else "vld1q_f32(&")
      else (if same then "vdup_n_u8(" else "vld1_u8(&")
    op ++ cell ++ ")"

def load (s : Spec) (q : Plan) (buf k : String) :=
  let n := toString (groups s q)
  [vecTy s q ++ " " ++ buf ++ "a[" ++ n ++ "], " ++ buf ++ "b[" ++ n ++ "];"] ++
  slots s q [buf ++ "a[g] = " ++ source s q true k ++ ";",
             buf ++ "b[g] = " ++ source s q false k ++ ";"]

def update (s : Spec) (q : Plan) :=
  slots s q (if !q.simd then scalar s.mode "acc[g]" "ca[g]" "cb[g]"
  else if fp s then ["acc[g] = vaddq_f32(acc[g], vmulq_f32(ca[g], cb[g]));"]
  else (if s.mode == .squared then
     ["uint8x8_t diff = vabd_u8(ca[g], cb[g]);","uint16x8_t z = vmull_u8(diff, diff);"]
    else ["uint16x8_t z = vmull_u8(ca[g], cb[g]);"]) ++
    ["lo[g] = vaddw_u16(lo[g], vget_low_u16(z));",
     "hi[g] = vaddw_u16(hi[g], vget_high_u16(z));"])

def runK (s : Spec) (q : Plan) :=
  let k := ix s.k
  let lo := first q
  let hi := last s q
  if q.pipe then
    scope ("if (" ++ lo ++ " < " ++ hi ++ ")")
      (["size_t " ++ k ++ " = " ++ lo ++ ";"] ++ load s q "c" k ++
       scope ("for (; " ++ k ++ " + 1 < " ++ hi ++ "; ++" ++ k ++ ")")
        (load s q "n" ("(" ++ k ++ " + 1)") ++ update s q ++
          slots s q ["ca[g] = na[g];","cb[g] = nb[g];"]) ++ update s q)
  else loop k lo hi (load s q "c" k ++ update s q)

def many (s : Spec) (q : Plan) :=
  let n := toString (groups s q)
  let dst := "out[" ++ offset s (row s q) ++ "]"
  let more := "out[" ++ offset s (row s q) ++ " + 4]"
  let (decl, init, done) :=
    if !q.simd then
      (outTy s ++ " acc[" ++ n ++ "];",
       ["acc[g] = " ++ (if q.block = 0 then "0" else dst) ++ ";"], [dst ++ " = acc[g];"])
    else if fp s then
      ("float32x4_t acc[" ++ n ++ "];",
       ["acc[g] = " ++ (if q.block = 0 then "vdupq_n_f32(0)" else "vld1q_f32(&" ++ dst ++ ")") ++ ";"],
       ["vst1q_f32(&" ++ dst ++ ", acc[g]);"])
    else
      let get := fun addr => if q.block = 0 then "vdupq_n_u32(0)" else "vld1q_u32(&" ++ addr ++ ")"
      ("uint32x4_t lo[" ++ n ++ "], hi[" ++ n ++ "];",
       ["lo[g] = " ++ get dst ++ ";", "hi[g] = " ++ get more ++ ";"],
       ["vst1q_u32(&" ++ dst ++ ", lo[g]);","vst1q_u32(&" ++ more ++ ", hi[g]);"])
  [decl] ++ slots s q init ++ reduction q (runK s q) ++ slots s q done

def columns (s : Spec) (q : Plan) :=
  let x := ix s.x
  let w := toString q.width
  let lo := if q.block = 0 then "0" else "xb"
  let hi := if q.block = 0 then dim s.x else "xe"
  if q.width = 1 && !q.pipe then loop x lo hi (one s q)
  else ["size_t " ++ x ++ " = " ++ lo ++ ";"] ++
    scope ("for (; " ++ hi ++ " - " ++ x ++ " >= " ++ w ++ "; " ++ x ++ " += " ++ w ++ ")")
      (many s q) ++ scope ("for (; " ++ x ++ " < " ++ hi ++ "; ++" ++ x ++ ")") (one s q)

def strip (var stop n : String) (width : Nat) (body : Code) :=
  let w := toString width
  scope ("for (size_t " ++ var ++ " = 0; " ++ var ++ " < " ++ n ++ "; " ++ var ++ " += " ++ w ++ ")")
    (("size_t " ++ stop ++ " = " ++ n ++ " - " ++ var ++ " < " ++ w ++
      " ? " ++ n ++ " : " ++ var ++ " + " ++ w ++ ";") :: body)

def blocked (s : Spec) (q : Plan) :=
  let pack := if q.pack then
    [inputTy s ++ " panel[" ++ toString q.chunk ++ "][" ++ toString q.block ++ "];"] ++
    loop (ix s.k) "kb" "ke" (loop (ix s.x) "xb" "xe"
      [panel (ix s.x) (ix s.k) ++ " = b[" ++ access s s.b (ix s.x) (ix s.k) ++ "];"])
    else []
  ["if (" ++ String.intercalate " || " (s.outputs.map fun i => "!" ++ dim i) ++ ") return;"] ++
  nest s.outputs ["out[" ++ offset s (ix s.x) ++ "] = 0;"] ++
  strip "xb" "xe" (dim s.x) q.block (nest q.sums
    (strip "kb" "ke" (dim s.k) q.chunk (pack ++ nest q.outer (columns s q))))

def render (s : Spec) (q : Plan) :=
  prologue s q.simd (if q.block = 0 then nest q.outer (columns s q) else blocked s q)

end CLean.Numeric.C
