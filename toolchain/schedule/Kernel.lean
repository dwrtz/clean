import Tiles
namespace CLean.Scan.Tiles

/-- Distinct register names for every (stream, SSA definition). -/
def key (s j : Nat) := 8*j+s

theorem privateRegister {s t j k : Nat} (a : s < 8) (b : t < 8)
    (same : key s j = key t k) : s = t ∧ j = k := by
  unfold key at same
  omega

def localReg (s : Nat) (x : Inst) : Inst :=
  match x with
  | .bin op a b => .bin op (key s a) (key s b)
  | .pick c a b => .pick (key s c) (key s a) (key s b)
  | .delay seed a => .delay seed (key s a)
  | _ => x

def line (s : String) := "            " ++ s ++ ";\n"

def issueOne (extra : String) (buffered : Bool) (s : Nat) (x : Inst) (j : Nat) :=
  let name := reg (key s j)
  let value := match x with
    | .load k => if buffered then "cur" ++ name else rhs true j (.load (16*s+k))
    | _ => rhs true j (localReg s x)
  let update := match x with
    | .delay _ a => extra ++ line (delayName true j ++ " = " ++ reg (key s a))
    | _ => ""
  extra ++ line (ty true ++ name ++ " = " ++ value) ++ update

def emitTile (q : Plan) (b : Pass) (extra := "") : String :=
  let work := issue q.order b.code.zipIdx q.interleave
  let ops := String.join (work.map fun (s,x,j) => issueOne extra q.pipeline s x j)
  ops ++ String.join (q.order.map fun s =>
    sinks true {b with sinks := b.sinks.map fun (m,r) => (m,key s r)} extra)

inductive Phase | fill | advance | rotate

def bufferedLoads (q : Plan) (b : Pass) (phase : Phase) :=
  String.join (q.order.map fun s =>
    String.join (b.code.zipIdx.map fun (x,j) => match x with
      | .load k =>
        let name := reg (key s j)
        match phase with
        | .fill => line (ty true ++ "cur" ++ name ++ " = " ++ rhs true j (.load (16*s+k)))
        | .advance => "    " ++ line (ty true ++ "next" ++ name ++ " = " ++
            rhs true j (.load (q.step+16*s+k)))
        | .rotate => "    " ++ line ("cur" ++ name ++ " = next" ++ name)
      | _ => ""))

def mainLoop (q : Plan) (b : Pass) :=
  let step := toString q.step
  let run := emitTile q b
  if q.pipeline then
    "        if (end >= " ++ step ++ ") {\n" ++ bufferedLoads q b .fill ++
    "            while (end - i >= " ++ toString (2*q.step) ++ ") {\n" ++
    bufferedLoads q b .advance ++ emitTile q b "    " ++ bufferedLoads q b .rotate ++
    "    " ++ line ("i += " ++ step) ++ "            }\n" ++ run ++
    line ("i += " ++ step) ++ "        }\n"
  else
    "        for (; end - i >= " ++ step ++ "; i += " ++ step ++ ") {\n" ++
    run ++ "        }\n"

def render (reach : Nat) (q : Plan) (b : Pass) :=
  -- Preserve the exact incumbent bytes, including the one-block cleanup.
  if q.order == [0] && !q.pipeline then emit reach [b] else
  let endpoint := if reach = 0 then "n" else
    "n > " ++ toString reach ++ " ? n - " ++ toString reach ++ " : 0"
  let setup := String.join (b.sinks.zipIdx.map fun ((m,_),j) =>
    "        uint64_t r" ++ toString j ++ " = " ++ toString m.unit ++ ";\n")
  let stores := String.join (b.sinks.zipIdx.map fun (_,j) =>
    "        out[" ++ toString j ++ "] = r" ++ toString j ++ ";\n")
  "#include <stddef.h>\n#include <stdint.h>\n#include <arm_neon.h>\n\n" ++
  "static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {\n" ++
  "    const size_t end = " ++ endpoint ++ ";\n    {\n        size_t i = 0;\n" ++
  setup ++ init true false b.code ++ mainLoop q b ++
  "        for (; end - i >= 16; i += 16) {\n" ++ loopBody true b ++ "        }\n" ++
  init false true b.code ++ "        for (; i < end; ++i) {\n" ++
  loopBody false b ++ "        }\n" ++ stores ++ "    }\n}\n"

def legal (reach : Nat) (b : Pass) :=
  b.vector && b.guard.isNone && valid reach [b]

/-- Require schedule legality, source identity and semantic equality. The
    scalar source and specification belong to the audited owner module. -/
def Contract (s : Spec) (scalar proposed : String) : Prop :=
  (∃ a, Implements s scalar a) ∧
  ∃ b q, proposed = render s.reach q b ∧ legal s.reach b ∧
    q.bounded ∧ q.permutation ∧ q.respects b ∧
    ∀ p n, n < 2^56 →
      b.outputs.map (value q p (n-s.reach)) = s.run p n ∧
      ∀ x ∈ b.outputs.map (value q p (n-s.reach)), x < 2^64

theorem certify (s : Spec) (scalar proposed : String) (a : Program) (b : Pass)
    (q : Plan) (es : List Edit)
    (original : scalar = emit s.reach a) (safe : valid s.reach a)
    (goal : decode a = s.outputs) (size : q.bounded) (perm : q.permutation)
    (ordered : q.respects b) (ssa : legal s.reach b)
    (laws : es.all Edit.valid) (graph : b.outputs = s.outputs.map (transform es))
    (text : proposed = render s.reach q b) :
    Contract s scalar proposed := by
  have base : Implements s scalar a := by
    apply sound s scalar a [] original safe rfl
    rw [goal]
    exact (List.map_id _).symm
  refine ⟨⟨a,base⟩,b,q,text,ssa,size,perm,ordered,fun p n hn => ?_⟩
  have eq : value q p (n-s.reach) = Output.value p (n-s.reach) :=
    funext (equivalent q perm p (n-s.reach))
  rw [eq]
  constructor
  · rw [graph,List.map_map,Spec.run]
    exact List.map_congr_left fun o _ => preserve es laws o p _
  · intro x hx
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp hx
    exact safeValue o p _ (by omega)

end CLean.Scan.Tiles
