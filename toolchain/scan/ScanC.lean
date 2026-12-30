import Rewrite

namespace CLean.Scan

/- This is the complete C grammar. No identifier, type, statement,
   preprocessor directive or literal comes from arbitrary candidate text. -/
def Op.scalar (a b : String) (op : Op) : String :=
  match op with
  | .lo => a ++ " < " ++ b ++ " ? " ++ a ++ " : " ++ b
  | .hi => a ++ " > " ++ b ++ " ? " ++ a ++ " : " ++ b
  | _ =>
    let sym := match op with
      | .add => "+" | .sub => "-" | .mul => "*" | .band => "&" | .bor => "|" | .xor => "^"
      | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
      | _ => ""
    a ++ " " ++ sym ++ " " ++ b

def Op.neon (a b : String) (op : Op) : String :=
  let call := fun s => s ++ "q_u8(" ++ a ++ ", " ++ b ++ ")"
  let pred := fun s => "vshrq_n_u8(" ++ s ++ ", 7)"
  match op with
  | .add => call "vadd" | .sub => call "vsub" | .mul => call "vmul"
  | .band => call "vand" | .bor => call "vorr" | .xor => call "veor"
  | .lo => call "vmin" | .hi => call "vmax"
  | .eq => pred (call "vceq") | .ne => pred ("vmvnq_u8(" ++ call "vceq" ++ ")")
  | .lt => pred (call "vclt") | .le => pred (call "vcle")
  | .gt => pred (call "vcgt") | .ge => pred (call "vcge")

def reg (i : Nat) := "v" ++ toString i
def delayName (vec : Bool) (i : Nat) := (if vec then "d" else "h") ++ toString i
def ty (vec : Bool) := if vec then "uint8x16_t " else "uint8_t "
def literal (vec : Bool) (v : UInt8) :=
  if vec then "vdupq_n_u8(" ++ toString v.toNat ++ ")" else toString v.toNat

def rhs (vec : Bool) (i : Nat) : Inst → String
  | .load k =>
    let off := if k = 0 then "" else " + " ++ toString k
    if vec then "vld1q_u8(p + i" ++ off ++ ")" else "p[i" ++ off ++ "]"
  | .lit v => literal vec v
  | .bin op a b => if vec then op.neon (reg a) (reg b) else op.scalar (reg a) (reg b)
  | .pick c a b =>
    if vec then "vbslq_u8(vceqzq_u8(" ++ reg c ++ "), " ++ reg b ++ ", " ++ reg a ++ ")"
    else reg c ++ " ? " ++ reg a ++ " : " ++ reg b
  | .delay _ x => if vec then "vextq_u8(" ++ delayName true i ++ ", " ++ reg x ++ ", 15)"
                  else delayName false i

def body (vec : Bool) (code : List Inst) (start : Nat := 0) (extra : String := "") :=
  String.join ((code.zipIdx start).map fun (x,i) =>
    extra ++ "            " ++ ty vec ++ reg i ++ " = " ++ rhs vec i x ++ ";\n" ++
    match x with
    | .delay _ a => extra ++ "            " ++ delayName vec i ++ " = " ++ reg a ++ ";\n"
    | _ => "")

def init (vec tail : Bool) (code : List Inst) :=
  String.join (code.zipIdx.map fun (x,i) =>
    match x with
    | .delay d _ =>
      let value := if tail then "vgetq_lane_u8(" ++ delayName true i ++ ", 15)" else literal vec d
      "        " ++ ty vec ++ delayName vec i ++ " = " ++ value ++ ";\n"
    | _ => "")

def sinks (vec : Bool) (pass : Pass) (extra : String := "") :=
  String.join (pass.sinks.zipIdx.map fun ((m,i),j) =>
    let r := "r" ++ toString j
    let op := match m with
      | .sum => "vaddlvq_u8" | .minimum => "vminvq_u8" | .maximum => "vmaxvq_u8"
    let arg := match pass.guard with
      | none => reg i
      | some g => "vbslq_u8(vceqzq_u8(" ++ reg g ++ "), vdupq_n_u8(0), " ++ reg i ++ ")"
    let v := if vec then op ++ "(" ++ arg ++ ")" else reg i
    let line := match m with
      | .sum => r ++ " += " ++ v
      | .minimum => "if (" ++ v ++ " < " ++ r ++ ") " ++ r ++ " = " ++ v
      | .maximum => "if (" ++ v ++ " > " ++ r ++ ") " ++ r ++ " = " ++ v
    extra ++ "            " ++ line ++ ";\n")

def loopBody (vec : Bool) (pass : Pass) :=
  match pass.guard with
  | none => body vec pass.code ++ sinks vec pass
  | some g =>
    let test := if vec then "vmaxvq_u8(" ++ reg g ++ ")" else reg g
    let work := body vec (pass.code.drop (g+1)) (g+1) "    " ++ sinks vec pass "    "
    body vec (pass.code.take (g+1)) ++ "            if (" ++ test ++ ") {\n" ++
      work ++ "            }\n"

def emitPass (offset : Nat) (b : Pass) :=
  let setup := String.join (b.sinks.zipIdx.map fun ((m,_),j) =>
    "        uint64_t r" ++ toString j ++ " = " ++ toString m.unit ++ ";\n")
  let vec := if b.vector then init true false b.code ++
    "        for (; end - i >= 16; i += 16) {\n" ++ loopBody true b ++ "        }\n"
    else ""
  let stores := String.join (b.sinks.zipIdx.map fun (_,j) =>
    "        out[" ++ toString (offset+j) ++ "] = r" ++ toString j ++ ";\n")
  "    {\n        size_t i = 0;\n" ++ setup ++ vec ++ init false b.vector b.code ++
  "        for (; i < end; ++i) {\n" ++ loopBody false b ++
  "        }\n" ++ stores ++ "    }\n"

def emitPasses (j : Nat) : Program → String
  | [] => ""
  | b::bs => emitPass j b ++ emitPasses (j+b.sinks.length) bs

def emit (reach : Nat) (prog : Program) : String :=
  let endpoint := if reach = 0 then "n" else
    "n > " ++ toString reach ++ " ? n - " ++ toString reach ++ " : 0"
  "#include <stddef.h>\n#include <stdint.h>\n" ++
  (if prog.any Pass.vector then "#include <arm_neon.h>\n" else "") ++
  "\nstatic inline void scan(const uint8_t *p, size_t n, uint64_t *out) {\n" ++
  "    const size_t end = " ++ endpoint ++ ";\n" ++ emitPasses 0 prog ++ "}\n"

def Implements (s : Spec) (src : String) (prog : Program) : Prop :=
  src = emit s.reach prog ∧ valid s.reach prog ∧
  ∀ p n, n < 2^56 → run prog p (n-s.reach) = s.run p n ∧
    ∀ x ∈ run prog p (n-s.reach), x < 2^64

/-- The independent specification and both captured headers are inputs
    from an earlier module. Witnesses are supplied by the untrusted agent. -/
def Contract (s : Spec) (original proposed : String) : Prop :=
  ∃ a b, Implements s original a ∧ Implements s proposed b

theorem sound (s : Spec) (src : String) (prog : Program) (edits : List Edit)
    (text : src = emit s.reach prog) (live : valid s.reach prog)
    (laws : edits.all Edit.valid)
    (shape : decode prog = s.outputs.map (transform edits)) : Implements s src prog := by
  refine ⟨text,live,fun p n hn => ?_⟩
  rw [schedule]
  constructor
  · rw [shape, List.map_map, Spec.run]
    exact List.map_congr_left fun o _ => preserve edits laws o p _
  · intro x hx
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp hx
    exact safeValue o p _ (by omega)

theorem certify (s : Spec) (original proposed : String) (a b : Program) (edits : List Edit)
    (inText : original = emit s.reach a) (outText : proposed = emit s.reach b)
    (inSafe : valid s.reach a) (outSafe : valid s.reach b)
    (scalar : decode a = s.outputs) (laws : edits.all Edit.valid)
    (graph : decode b = s.outputs.map (transform edits)) :
    Contract s original proposed := by
  refine ⟨a,b,sound _ _ _ [] inText inSafe rfl ?_, sound _ _ _ edits outText outSafe laws graph⟩
  rw [scalar]
  exact (List.map_id _).symm

end CLean.Scan
