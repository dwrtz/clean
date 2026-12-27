namespace CLean.Streams

/-- Two operations share the same chunk loop and close protocol. -/
inductive Mode | compare | copy
  deriving DecidableEq

def width := 8192

def render (m : Mode) : String :=
  let checking := m == .compare
  "void " ++ (if checking then "require_equal" else "copy_file") ++
  "(const char *left,const char *right) {\n" ++
  "    FILE *a=open_file(left,\"rb\"), *b=open_file(right,\"" ++
    (if checking then "rb" else "wbx") ++ "\");\n" ++
  "    unsigned char x[" ++ toString width ++ "]" ++
    (if checking then ",y[" ++ toString width ++ "]" else "") ++ ";\n" ++
  "    int ok=1;\n    for (;;) {\n        size_t n=fread(x,1,sizeof x,a);\n" ++
  (if checking then
     "        size_t m=fread(y,1,sizeof y,b);\n        if (n!=m || memcmp(x,y,n)) { ok=0; break; }\n"
   else
     "        if (n && fwrite(x,1,n,b)!=n) { ok=0; break; }\n") ++
  "        if (n<sizeof x) {\n            if (!feof(a)" ++
    (if checking then " || !feof(b)" else "") ++ ") ok=0;\n" ++
  "            break;\n        }\n    }\n    if (ferror(a) || ferror(b)) ok=0;\n" ++
  "    if (fclose(a)) ok=0;\n    if (fclose(b)) ok=0;\n" ++
  "    if (!ok) reject(\"" ++
    (if checking then "files differ or I/O failed: %s and %s" else "copy failed: %s to %s") ++
    "\",left,right);\n}\n"

def profileText := render .compare ++ "\n" ++ render .copy

set_option maxRecDepth 4096 in
theorem profile : streamSource = profileText := rfl

abbrev Bytes := List UInt8

/-- A successful write contributes the prefix actually transferred.
    Comparisons read independent bytes. A partial transfer is observable. -/
structure Chunk (m : Mode) where
  x : Bytes
  y : Bytes
  bound : x.length ≤ width
  other : y.length ≤ width
  write : m = .copy → ∃ rest, x = y ++ rest
  eofA : Bool
  eofB : Bool

variable {m : Mode}

def same (c : Chunk m) : Bool :=
  if m = .compare then c.x.length == c.y.length && c.x == c.y
  else c.x.isEmpty || c.y.length == c.x.length

def last (c : Chunk m) : Bool := c.eofA && (m == .copy || c.eofB)

theorem agree (c : Chunk m) : same c = true ↔ c.x = c.y := by
  unfold same
  split
  · simp only [Bool.and_eq_true,beq_iff_eq]
    exact ⟨fun h => h.2,fun eq => ⟨congrArg List.length eq,eq⟩⟩
  next h =>
    obtain ⟨rest,eq⟩ := c.write (by cases m <;> simp_all)
    rw [eq]
    simp only [Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq, List.length_append]
    constructor
    · rintro (empty | count)
      · obtain ⟨_,rfl⟩ := List.append_eq_nil_iff.mp empty
        simp
      · have : rest = [] := List.length_eq_zero_iff.mp (by omega)
        simp [this]
    · intro h
      exact Or.inr (by simpa only [List.length_append] using congrArg List.length h.symm)

theorem bounds (c : Chunk m) :
    c.x.length ≤ width ∧ c.y.length ≤ width ∧
    (m = .compare → c.x.length = c.y.length → ∀ i < c.x.length, i < c.y.length) ∧
    (m = .copy → c.y.length ≤ c.x.length) := by
  refine ⟨c.bound,c.other,fun _ eq _ i => eq ▸ i,?_⟩
  intro copy
  obtain ⟨r,eq⟩ := c.write copy
  simp [eq]

/-- No success on an exhausted trace. A full final block requires
    another read, including when the file size is a multiple of width. -/
def loop : List (Chunk m) → Bool
  | [] => false
  | c::cs => same c && if c.x.length < width then last c && cs.isEmpty else loop cs

def left (cs : List (Chunk m)) : Bytes := cs.flatMap Chunk.x
def right (cs : List (Chunk m)) : Bytes := cs.flatMap Chunk.y

theorem complete (cs : List (Chunk m)) (ok : loop cs = true) :
    left cs = right cs ∧ (∃ c, cs.getLast? = some c ∧ last c = true) ∧
    (cs.length - 1) * width ≤ (left cs).length ∧ cs.length ≤ (left cs).length + 1 := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    simp only [loop,Bool.and_eq_true] at ok
    have eq := (agree c).mp ok.1
    by_cases short : c.x.length < width
    · have endRead : (last c && cs.isEmpty) = true := by simpa only [if_pos short] using ok.2
      obtain ⟨endOk,empty⟩ := Bool.and_eq_true_iff.mp endRead
      have : cs = [] := List.isEmpty_iff.mp empty
      subst cs
      simp [left,right,eq,endOk]
    · have more : loop cs = true := by simpa only [if_neg short] using ok.2
      obtain ⟨all,⟨z,lastZ,eof⟩,bound,progress⟩ := ih more
      have len : c.x.length = width := Nat.le_antisymm c.bound (Nat.le_of_not_lt short)
      have ne : cs ≠ [] := by intro h; rw [h,loop] at more; contradiction
      have pos := List.length_pos_iff.mpr ne
      have costs : cs.length * width = (cs.length-1) * width + width := by
        conv => lhs; arg 1; rw [← Nat.sub_add_cancel pos]
        rw [Nat.add_mul, Nat.one_mul]
      refine ⟨?_,⟨z,?_,eof⟩,?_,?_⟩
      · change c.x ++ left cs = c.y ++ right cs
        rw [eq,all]
      · cases cs with
        | nil => exact absurd rfl ne
        | cons a as => exact lastZ
      · change _ ≤ (c.x ++ left cs).length
        simp only [List.length_cons,Nat.add_sub_cancel,List.length_append,len]
        omega
      · change _ ≤ (c.x ++ left cs).length + 1
        simp only [List.length_cons,List.length_append,len]
        unfold width at *
        omega

structure Close where
  errA : Bool
  errB : Bool
  failedA : Bool
  failedB : Bool

def finish (ok : Bool) (f : Close) :=
  ok && !(f.errA || f.errB) && !f.failedA && !f.failedB

theorem accepted (cs : List (Chunk m)) (f : Close) (ok : finish (loop cs) f = true) :
    left cs = right cs ∧ f.errA = false ∧ f.errB = false ∧
    f.failedA = false ∧ f.failedB = false ∧ cs.length ≤ (left cs).length + 1 := by
  simp [finish] at ok
  obtain ⟨⟨⟨runs,ea,eb⟩,a⟩,b⟩ := ok
  obtain ⟨eq,_,_,progress⟩ := complete cs runs
  exact ⟨eq,ea,eb,a,b,progress⟩

end CLean.Streams
