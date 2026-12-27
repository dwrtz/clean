/-!
The report suffix consumed by audit.h's permitted function. The argument
is the entire byte sequence visible before the terminating NUL. Calls to
the C string library are modeled by list operations. File reads, Lean's
printer and the C implementation of these primitives remain assumptions.
-/
namespace CLean.AuditProof

def extName := "propext"
def choiceName := "Classical.choice"
def quotName := "Quot.sound"
def freeSentence := "does not depend on any axioms"
def listIntro := "depends on axioms: ["

/-- Pin the complete parser using the same name table and fixed phrases
    as the byte-level semantics below. The surrounding C control flow
    and standard-library bindings remain part of the profile assumptions. -/
def renderer : String :=
  "static int permitted(const char *s) {\n" ++
  "    if (!strcmp(s,\"" ++ freeSentence ++ "\")) return 1;\n" ++
  "    const char *prefix=\"" ++ listIntro ++ "\";\n" ++
  "    if (strncmp(s,prefix,strlen(prefix))) return 0;\n" ++
  "    s+=strlen(prefix);\n" ++
  "    static const char *const ok[]={\"" ++ extName ++ "\",\"" ++ choiceName ++ "\",\"" ++ quotName ++ "\"};\n" ++
  "    uint64_t codes[3],used[3]={0};\n" ++
  "    struct cl_state check={0,0,codes,used};\n" ++
  "    for (;;) {\n" ++
  "        if (check.cursor==3) return 0;\n" ++
  "        size_t n=strcspn(s,\",]\");\n" ++
  "        unsigned i=0;\n" ++
  "        while (i<3 && (n!=strlen(ok[i]) || memcmp(s,ok[i],n))) ++i;\n" ++
  "        codes[check.cursor++]=i;\n" ++
  "        s+=n;\n" ++
  "        if (!strcmp(s,\"]\")) break;\n" ++
  "        if (strncmp(s,\", \",2)) return 0;\n" ++
  "        s+=2;\n" ++
  "    }\n" ++
  "    cl_policy(&check);\n" ++
  "    return check.ok==1;\n" ++
  "}\n" ++
  "\n" ++
  "void audit_log(const char *file,const char *log,const struct audits *a) {\n" ++
  "    char *text=read_text(log), *p=text;\n" ++
  "    for (size_t i=0;i<a->count;++i) {\n" ++
  "        char *nl=strchr(p,'\\n');\n" ++
  "        if (!nl) {\n" ++
  "            free(text);\n" ++
  "            reject(\"missing audit for %s\",a->names[i]);\n" ++
  "        }\n" ++
  "        *nl=0;\n" ++
  "        char prefix[NAME_LEN+40];\n" ++
  "        size_t n=(size_t)snprintf(prefix,sizeof prefix,\"'%s' \",a->names[i]);\n" ++
  "        if (n>=sizeof prefix || strncmp(p,prefix,n) || !permitted(p+n)) {\n" ++
  "            fprintf(stderr,\"unexpected declaration or axioms: %s\\n\",p);\n" ++
  "            free(text);\n" ++
  "            reject(\"invalid Lean audit for %s\",a->names[i]);\n" ++
  "        }\n" ++
  "        p=nl+1;\n" ++
  "    }\n" ++
  "    if (*p) {\n" ++
  "        fprintf(stderr,\"unexpected Lean output: %s\\n\",p);\n" ++
  "        free(text);\n" ++
  "        reject(\"extra Lean audit output\");\n" ++
  "    }\n" ++
  "    free(text);\n" ++
  "    printf(\"Checked %zu declarations in %s\\n\",a->count,file);\n" ++
  "}\n"

set_option maxRecDepth 8192 in
theorem profile : auditSource = renderer := rfl

abbrev Octets := List UInt8
def ascii (s : String) : Octets := s.toList.flatMap String.utf8EncodeChar

def known (x : Octets) :=
  x = ascii extName ∨ x = ascii choiceName ∨ x = ascii quotName

/-- Length and byte equality together implement the bounded memcmp.
    Falling off the table encodes an unknown token as 3. -/
def code (x : Octets) : UInt64 :=
  if x = ascii extName then 0 else
  if x = ascii choiceName then 1 else
  if x = ascii quotName then 2 else 3

private theorem code_ok (x : Octets) : (code x).toNat < 3 ↔ known x := by
  unfold code known
  split
  · next h => exact iff_of_true (by decide) (.inl h)
  · next h =>
    split
    · next g => exact iff_of_true (by decide) (.inr (.inl g))
    · next g =>
      split
      · next k => exact iff_of_true (by decide) (.inr (.inr k))
      · next k => exact iff_of_false (by decide) (by simp [h,g,k])

private theorem distinct {x y : Octets} (hx : known x) (hy : known y) :
    (code x).toNat = (code y).toNat → x = y := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> decide

def initial (xs : List Octets) : Proc.State where
  word name := if name = "cursor" then UInt64.ofNat xs.length else 0
  size _ := 3
  cell name i := if name = "codes" then code (xs[i]?.getD []) else 0

def accepted (xs : List Octets) :=
  ∃ t, Proc.Runs Policy.Translation.program Policy.cl_policy (initial xs) t ∧ t.word "ok" = 1

/-- At most three tokens reach the verified procedure. Acceptance is
    exactly membership in the fixed table with no repeated token. -/
theorem policy {xs : List Octets} (small : xs.length ≤ 3) :
    accepted xs ↔ (∀ x ∈ xs, known x) ∧ xs.Nodup := by
  have size : ((initial xs).word "cursor").toNat = xs.length := by
    change (UInt64.ofNat xs.length).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have read (i : Nat) (hi : i < xs.length) : (initial xs).cell "codes" i = code xs[i] := by
    simp [initial,List.getElem?_eq_getElem hi]
  obtain ⟨t,run,ok,_⟩ := Self.audit (initial xs) ⟨by rw [size]; exact small,
    Nat.le_refl _, fun _ _ => rfl⟩
  have iff : accepted xs ↔ Self.validReport (initial xs) := by
    constructor
    · rintro ⟨u,exec,yes⟩
      exact ok.mp ((run.deterministic exec).symm ▸ yes)
    · exact fun h => ⟨t,run,ok.mpr h⟩
  rw [iff,Self.validReport,size,List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
      rw [← code_ok,← read i hi]
      exact (h i hi).1
    · intro i j hi hj lt eq
      apply (h i hi).2 j lt hj
      rw [read i hi, read j hj, eq]
  · rintro ⟨allowed,unique⟩ i hi
    have hx := allowed _ (List.getElem_mem hi)
    rw [read i hi]
    refine ⟨(code_ok _).mpr hx,?_⟩
    intro j lt hj
    rw [read j hj]
    exact fun same => unique i j hi hj lt (distinct hx (allowed _ (List.getElem_mem hj)) same)

private def ordinary (b : UInt8) := b != 44 && b != 93

/-- Each strcspn scans up to the first comma or closing bracket.
    The remaining capacity decreases even on an empty token. -/
def scan : Nat → Octets → Option (List Octets)
  | 0, _ => none
  | n+1, s =>
    let x := s.takeWhile ordinary
    let rest := s.dropWhile ordinary
    if rest = [93] then some [x] else
    if rest.take 2 = [44,32] then (scan n (rest.drop 2)).map (x :: ·) else none

def printList : List Octets → Octets
  | [] => []
  | x :: xs => x ++ (if xs = [] then [93] else [44,32] ++ printList xs)

private theorem scanned {n : Nat} {s : Octets} {xs : List Octets}
    (h : scan n s = some xs) : xs ≠ [] ∧ xs.length ≤ n ∧ s = printList xs := by
  induction n generalizing s xs with
  | zero => cases h
  | succ n ih =>
    rw [scan] at h
    have eq : s = s.takeWhile ordinary ++ s.dropWhile ordinary :=
      List.takeWhile_append_dropWhile.symm
    split at h
    · next last =>
      cases h
      rw [last] at eq
      exact ⟨by simp,by simp,eq⟩
    · split at h
      · next comma =>
        obtain ⟨ys,ok,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨ne,small,text⟩ := ih ok
        have suffix := List.take_append_drop 2 (s.dropWhile ordinary)
        rw [comma,text] at suffix
        rw [← suffix] at eq
        refine ⟨by simp,Nat.succ_le_succ small,?_⟩
        rw [printList,if_neg ne]
        exact eq
      · cases h

private theorem cut {x : Octets} (h : known x) (ys : Octets) (b : UInt8)
    (stop : ordinary b = false) :
    (x ++ b::ys).takeWhile ordinary = x ∧
    (x ++ b::ys).dropWhile ordinary = b::ys := by
  have clean : x.takeWhile ordinary = x ∧ x.dropWhile ordinary = [] := by
    rcases h with rfl|rfl|rfl <;> decide
  simp [List.takeWhile_append,List.dropWhile_append,clean,stop]

private theorem rescanned {n : Nat} {xs : List Octets} (full : xs ≠ [])
    (small : xs.length ≤ n) (valid : ∀ x ∈ xs, known x) :
    scan n (printList xs) = some xs := by
  induction xs generalizing n with
  | nil => contradiction
  | cons x xs ih =>
    cases n with
    | zero => simp at small
    | succ n =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
      rw [scan,printList]
      by_cases empty : xs = []
      · subst xs
        obtain ⟨a,b⟩ := cut head [] 93 (by decide)
        simp only [if_pos, a,b]
      · obtain ⟨a,b⟩ := cut head (32 :: printList xs) 44 (by decide)
        have recOk := ih empty (Nat.le_of_succ_le_succ small) tail
        simp [empty,a,b,recOk]

def freeText := ascii freeSentence
def lead := ascii listIntro

/-- Parsed spelling and the generated policy procedure must both succeed. -/
def permitted (s : Octets) :=
  s = freeText ∨ (s.take lead.length = lead ∧
    ∃ xs, scan 3 (s.drop lead.length) = some xs ∧ accepted xs)

/-- Exact spelling for every suffix. The no-axioms sentence must match
    in full. Otherwise the bracketed list is nonempty, contains only the
    three permitted names, in any order without duplicates, and ends
    immediately after the closing bracket. -/
theorem spelling (s : Octets) :
    permitted s ↔
      s = freeText ∨ ∃ xs, xs ≠ [] ∧ xs.length ≤ 3 ∧
        (∀ x ∈ xs, known x) ∧ xs.Nodup ∧ s = lead ++ printList xs := by
  apply or_congr_right
  constructor
  · rintro ⟨first,xs,read,pass⟩
    obtain ⟨full,small,rest⟩ := scanned read
    obtain ⟨valid,unique⟩ := (policy small).mp pass
    have eq := List.take_append_drop lead.length s
    rw [first,rest] at eq
    exact ⟨xs,full,small,valid,unique,eq.symm⟩
  · rintro ⟨xs,full,small,valid,unique,rfl⟩
    rw [List.take_left,List.drop_left]
    exact ⟨rfl,xs,rescanned full small valid,(policy small).mpr ⟨valid,unique⟩⟩

/-- Single quotes around the expected name and exactly one space.
    Names below the 96-byte slot limit fit the 104-byte print buffer. -/
def header (name : Octets) := [39] ++ name ++ [39,32]

theorem headerFits {name : Octets} (fits : name.length < 96) :
    (header name).length + 1 ≤ 104 := by
  simp [header]
  omega

private def inLine (b : UInt8) := b != 10

/-- The loop in audit_log. Take the first LF, test the expected name
    prefix and parse the rest of that line with permitted. -/
def checkLines : List Octets → Octets → Prop
  | [], s => s = []
  | name::names, s =>
    let line := s.takeWhile inLine
    let k := (header name).length
    line.take k = header name ∧ permitted (line.drop k) ∧
      ∃ rest, s.dropWhile inLine = 10 :: rest ∧ checkLines names rest

/-- Independent grammar for a complete transcript in expected order.
    Every line ends in LF, including the final one. -/
inductive Printed : List Octets → Octets → Prop where
  | empty : Printed [] []
  | next {name suffix names rest}
      (line : (header name ++ suffix).all inLine = true)
      (text : suffix = freeText ∨ ∃ xs, xs ≠ [] ∧ xs.length ≤ 3 ∧
        (∀ x ∈ xs, known x) ∧ xs.Nodup ∧ suffix = lead ++ printList xs)
      (more : Printed names rest) :
      Printed (name::names) ((header name ++ suffix) ++ 10 :: rest)

private theorem readLine {line : Octets} (ok : line.all inLine = true) (rest : Octets) :
    (line ++ 10 :: rest).takeWhile inLine = line ∧
    (line ++ 10 :: rest).dropWhile inLine = 10 :: rest := by
  induction line with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true _ _ |>.mp ok
    specialize ih tail
    simp [first, ih]

theorem transcript (names : List Octets) (s : Octets) :
    checkLines names s ↔ Printed names s := by
  constructor
  · induction names generalizing s with
    | nil =>
      intro h
      rw [checkLines] at h
      exact h ▸ Printed.empty
    | cons name names ih =>
      rw [checkLines]
      rintro ⟨first,good,rest,eq,more⟩
      have parts := List.take_append_drop (header name).length (s.takeWhile inLine)
      rw [first] at parts
      have text : s = s.takeWhile inLine ++ s.dropWhile inLine :=
        List.takeWhile_append_dropWhile.symm
      rw [eq,← parts] at text
      rw [text]
      exact .next (by rw [parts]; exact List.all_takeWhile) ((spelling _).mp good) (ih rest more)
  · intro h
    induction h with
    | empty => rfl
    | @next name suffix names rest line text _ ih =>
      obtain ⟨a,b⟩ := readLine line rest
      simp only [checkLines,a,b,List.take_left,List.drop_left]
      exact ⟨trivial,(spelling _).mpr text,rest,rfl,ih⟩

-- Exercise the exact spellings independently of the grammar renderer.
example : scan 3 (ascii "Quot.sound, propext, Classical.choice]") =
    some [ascii quotName,ascii extName,ascii choiceName] := by decide +kernel
example : scan 3 (ascii "propext,Quot.sound]") = none := by decide +kernel
example : scan 3 (ascii "propext] ") = none := by decide +kernel
example : scan 3 (ascii "a, b, c, d]") = none := by decide +kernel

-- Empty and repeated names can be tokenized. Policy must reject both.
example : ¬ permitted (ascii "depends on axioms: []") := by
  rintro (free|⟨_,xs,ok,pass⟩)
  · exact (by decide : ascii "depends on axioms: []" ≠ freeText) free
  · have same : xs = [[]] := Option.some.inj (ok.symm.trans (by decide +kernel))
    subst xs
    exact (by unfold known; decide : ¬ known []) (((policy (by decide)).mp pass).1 [] (by simp))

example : ¬ permitted (ascii "depends on axioms: [propext, propext]") := by
  rintro (free|⟨_,xs,ok,pass⟩)
  · exact (by decide : ascii "depends on axioms: [propext, propext]" ≠ freeText) free
  · have same : xs = [ascii extName,ascii extName] :=
      Option.some.inj (ok.symm.trans (by decide +kernel))
    subst xs
    have bad := ((policy (by decide)).mp pass).2
    simp at bad

end CLean.AuditProof
