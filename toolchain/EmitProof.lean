
namespace Emitter
open CLean CLean.Arena CLean.Visitor

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

/-- The captured translation unit must be byte-identical to the visitor
    profile instantiated with the verified action programs. -/
theorem bound : VisitorSource.Certified frontend :=
  VisitorSource.certify (by rfl)

/-- One iteration emits the low byte before testing the shifted word.
    Fuel exhaustion is explicit, so a long word cannot masquerade as a
    shorter output with a complete final byte. -/
private def lowBytes (n : UInt64) : Nat → Option (List UInt8)
  | 0 => none
  | k+1 =>
    let r := n >>> 8
    if r = 0 then some [n.toUInt8]
    else (lowBytes r k).map (n.toUInt8 :: ·)

private theorem shifted (n : UInt64) : (n >>> 8).toNat = n.toNat / 256 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem octets_exact (n : UInt64) (small : n < 2^24) :
    lowBytes n 3 = some (Scalar.octets n) := by
  have limit : n.toNat < 16777216 := UInt64.lt_iff_toNat_lt.mp small
  have a : n >>> 8 = 0 ↔ n < 256 := by
    rw [← UInt64.toNat_inj, shifted, UInt64.lt_iff_toNat_lt]
    change n.toNat / 256 = 0 ↔ n.toNat < 256
    omega
  have b : (n >>> 8) >>> 8 = 0 ↔ n < 65536 := by
    rw [← UInt64.toNat_inj, shifted, shifted, UInt64.lt_iff_toNat_lt]
    change n.toNat / 256 / 256 = 0 ↔ n.toNat < 65536
    omega
  have c : ((n >>> 8) >>> 8) >>> 8 = 0 := by
    rw [← UInt64.toNat_inj, shifted, shifted, shifted, UInt64.toNat_zero]
    omega
  have d : (n >>> 8) >>> 8 = n >>> 16 := by
    rw [← UInt64.toNat_inj, shifted, shifted, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    change n.toNat / 256 / 256 = n.toNat / 65536
    omega
  unfold Scalar.octets
  by_cases h : n < 256
  · rw [lowBytes, if_pos (a.mpr h), if_pos h]
  rw [lowBytes,if_neg (mt a.mp h),if_neg h]
  by_cases j : n < 65536
  · simp [lowBytes, b.mpr j, j]
  · simp [lowBytes, mt b.mp j, c, j]
    rw [d]

/-- Both the validity guard and packed-byte loop use functions from
    the checked translation of the compiler's own scalar unit. -/
theorem operators (o : Op) (t : Target) :
    let code := UInt64.ofNat o.code
    let n := Scalar.cl_spelling code (if t = .c then 0 else 1)
    Scalar.cl_prec code ≠ 0 ∧
      lowBytes n 3 = some ((o.symbol t).toList.flatMap String.utf8EncodeChar) := by
  obtain ⟨_,small,bytes⟩ := Scalar.cl_spelling_spec o t
  exact ⟨by cases o <;> decide, (octets_exact _ small).trans (congrArg some bytes)⟩

/-- In an initialized arena the complete traversal is safe and emits
    the specified four streams, for every stored scalar expression. -/
theorem exact {cap : Nat} {s : State cap} {i e} (h : Describes s i e) (ok : Valid s) :
    let r := ArenaC.traverse s i cap
    Safe s cap r ∧ r.ok = true ∧ collect s r.events = expected e :=
  ⟨by rw [ArenaC.traverse_eq]; exact walk_safe s i cap, bound.completed h ok⟩

open Scalar.Translation in
/-- Replacing any of the actual compiler's scalar translation streams
    by a shorter stream invalidates the combined acceptance predicate.
    The other outputs and the proposed program may change arbitrarily. -/
theorem noShortWrite {tags trace c target proposal : String} {fs : List Fn}
    (partialWrite : tags.utf8ByteSize < tokens.utf8ByteSize ∨
      trace.utf8ByteSize < ast.utf8ByteSize ∨ c.utf8ByteSize < native.utf8ByteSize ∨
      target.utf8ByteSize < defs.utf8ByteSize ∨ proposal.utf8ByteSize < termBytes.utf8ByteSize) :
    ¬ (validate src tags trace c target = .ok fs ∧ proposal = termUnit fs) := by
  rintro ⟨accepted,text⟩
  exact truncation all_checked partialWrite (complete accepted text)

open NativeParse

/-- A declaration is emitted at the end of the parse, before the arena
    is reset. The C and Lean binders use indices in declaration order.
    Trace and proposal preserve the names read from the source. -/
def declaration {cap : Nat} (o : Output cap) : Out :=
  let r := o.result
  let b := collect r.arena (ArenaC.traverse r.arena r.index.toNat cap).events
  let indices := List.range o.params.length
  let cs := String.join (indices.map fun i =>
    (if i = 0 then "" else ", ") ++ "uint64_t v" ++ toString i)
  let ls := String.join (indices.map fun i => "(v" ++ toString i ++ " : UInt64) ")
  let ps := String.join (o.params.map fun s => "param " ++ s ++ "\n")
  let names := String.intercalate ", " (o.params.map fun s => "\"" ++ s ++ "\"")
  ⟨"uint64_t " ++ o.name ++ "(" ++ cs ++ ") { return " ++ b.c ++ "; }\n",
   "def " ++ o.name ++ " " ++ ls ++ ": UInt64 := " ++ b.lean ++ "\n\n",
   "fn " ++ o.name ++ " " ++ toString o.params.length ++ "\n" ++ ps ++ b.trace,
   "⟨\"" ++ o.name ++ "\", [" ++ names ++ "], " ++ b.proposal ++ "⟩"⟩

def streams {cap : Nat} (f : File cap) : Out :=
  let ds := f.out.map declaration
  ⟨"#include <stdint.h>\n" ++ String.join (ds.map Out.c),
   "import Lean\nset_option maxHeartbeats 4000000\n\n" ++ String.join (ds.map Out.lean),
   String.join (ds.map Out.trace), "[" ++ String.intercalate ",\n " (ds.map Out.proposal) ++ "]"⟩

private def reference (fn : Fn) : Out :=
  ⟨renderDecl .c fn,renderDecl .lean fn,
   "fn " ++ fn.name ++ " " ++ toString fn.params.length ++ "\n" ++
     String.join (fn.params.map fun p => "param " ++ p ++ "\n") ++ tree fn.body,
   termFn fn⟩

/-- Full-file refinement, including all headers, declaration order,
    parameter numbering, separators, and terminal delimiters. -/
theorem assembled {src : String} {cap : Nat} {f : File cap} (ok : FileCorrect src f) :
    streams f = ⟨emitC f.functions,emitLean f.functions,traceUnit f.functions,termUnit f.functions⟩ ∧
    Accepted src f.labels (streams f).trace (streams f).c (streams f).lean f.functions := by
  have ds : f.out.map declaration = f.functions.map reference := by
    rw [File.functions,List.map_map]
    apply List.map_congr_left
    intro o member
    have h := ok.bodies o member
    unfold declaration
    simp only [(h.tree.outputs h.valid).2]
    rfl
  have eq : streams f = ⟨emitC f.functions,emitLean f.functions,traceUnit f.functions,termUnit f.functions⟩ := by
    simp only [streams,ds,List.map_map]
    rfl
  obtain ⟨ts,marks,p⟩ := ok.parsed
  refine ⟨eq,?_⟩
  rw [eq]
  exact ⟨ok.parsed,marks.coverage,ok.coverage,rfl,emitC_correct _ p.unitOK,emitLean_correct _ p.unitOK⟩

open Scalar.Translation in
/-- Replaying the compiler's parser and arena walker on checked.c
    reproduces the exact five streams checked during self-hosting. -/
theorem replay :
    ∃ f, SelfParser.replay = some f ∧ f.labels = tokens ∧
      streams f = ⟨native,defs,ast,termBytes⟩ := by
  obtain ⟨f,run,ok,programEq,labels,_⟩ := SelfParser.self
  refine ⟨f,run,labels,?_⟩
  rw [(assembled ok).1,programEq,all_checked.sourceC,all_checked.sourceLean,
    all_checked.accepted.tree_matches,all_checked.termText]

end Emitter
