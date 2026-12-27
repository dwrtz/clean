namespace LF
open CM Project CL

-- Extracted from select_shard, cm_get and read_slot. The caller supplies
-- the frames of the generation captured by the one SC root load. A null
-- root is represented by capacity zero. A hit samples a later value frame.
def extractedRoute (n k : Nat) : Nat := k &&& (n-1)

theorem extracted_route (n k : Nat) (valid : WidthOK n) :
    extractedRoute n k = k % n := Batch.mask_eq_mod valid k

-- A distinct exhaustion marker lets us prove the defensive return unreachable.
def extractedLoop (f : Nat → Obj) (cap k fallback : Nat) :
    Nat → Nat → Nat → Option (Nat × Reply)
  | 0, _, _ => none
  | left+1, d, i =>
    let seen := (f d).f_keys.buf.data i
    if seen = 0 then some (d,.get false fallback)
    else if seen = k then some (d+1,.get true ((f (d+1)).f_values.buf.data i))
    else extractedLoop f cap k fallback left (d+1) (if i+1 = cap then 0 else i+1)

def extracted (f : Nat → Obj) (cap k fallback : Nat) : Option (Nat × Reply) :=
  if k = 0 then some (0,.get false fallback)
  else if cap = 0 ∨ k = 0 then some (0,.get false fallback)
  else extractedLoop f cap k fallback cap 0 (k % cap)

def extractedReply (f : Nat → Obj) (cap k fallback : Nat) : Reply :=
  match extracted f cap k fallback with
  | some (_,r) => r
  | none => .get false fallback

private theorem extracted_loop_eq (f : Nat → Obj) (cap k fallback left d i : Nat) :
    extractedLoop f cap k fallback left d i = probeLoop f cap k fallback left d i := by
  induction left generalizing d i with
  | zero => rfl
  | succ _ ih => simp only [extractedLoop,probeLoop,ih]

theorem extracted_eq (f : Nat → Obj) (cap k fallback : Nat) :
    extracted f cap k fallback = probe f cap k fallback := by
  by_cases zero : k = 0 <;> simp [extracted,probe,zero,extracted_loop_eq]

theorem extracted_total {f : Nat → Obj} {cap : Nat} (h : Frames f cap) (k fallback : Nat) :
    ∃ t r, extracted f cap k fallback = some (t,r) ∧ t ≤ cap ∧
    Spec (view (f t)) (.get k fallback) r (view (f t)) := by
  rw [extracted_eq]
  exact probe_total h k fallback

theorem extracted_reply {f : Nat → Obj} {cap : Nat} (h : Frames f cap) (k fallback : Nat) :
    ∃ t ≤ cap, Spec (view (f t)) (.get k fallback) (extractedReply f cap k fallback) (view (f t)) := by
  obtain ⟨t,r,run,le,post⟩ := extracted_total h k fallback
  exact ⟨t,le,by simpa [extractedReply,run] using post⟩

end LF
