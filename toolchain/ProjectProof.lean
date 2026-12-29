/- The input to this model is the list of nonempty directives returned
   by tokenization. One bit per line records the success of its helper
   calls, including validation of paths, digests and proof obligations.
   The binder checks all arities and receipt arithmetic in the actual
   C context. The dispatch program below also renders the complete
   verification loop and its publication path, checked in the kernel. -/
namespace CLean.Project

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

inductive Phase
  | first | idle | writing (required : Bool) | sealed (required : Bool)
  deriving DecidableEq

def Phase.opened : Phase → Bool
  | .first | .idle => false
  | _ => true

def Phase.required : Phase → Bool
  | .writing r | .sealed r => r
  | _ => false

def Phase.pinned : Phase → Bool
  | .sealed _ => true
  | _ => false

inductive Guard
  | first | outside | declared | embedded | writable

def Guard.permits (p : Phase) : Guard → Bool
  | .first => p == .first
  | .outside => !p.opened
  | .declared => p.opened && p.required
  | .embedded => p.opened && p.pinned && !p.required
  | .writable => p.opened && !p.pinned

def Guard.render : Guard → String
  | .first => "first"
  | .outside => "!p.stream"
  | .declared => "p.stream && p.goals.count"
  | .embedded => "p.stream && *p.digest && !p.goals.count"
  | .writable => "p.stream && !*p.digest"

inductive Op
  | manifest | pin | unit | start | audit | embedded | digest | goals | oblige
  | newline | append | flow | source | bind
  deriving DecidableEq

def program : List Op :=
  [.manifest,.pin,.unit,.start,.audit,.embedded,.digest,.goals,.oblige,
   .newline,.append,.flow,.source,.bind]

structure Rule where
  guard : Guard
  keyword : String
  words : Nat
  variadic : Bool := false

def rule : Op → Rule
  | .manifest => ⟨.first,"manifest",3,false⟩
  | .pin      => ⟨.outside,"pin",3,false⟩
  | .unit     => ⟨.outside,"unit",4,false⟩
  | .start    => ⟨.outside,"module",2,false⟩
  | .audit    => ⟨.declared,"audit",1,false⟩
  | .embedded => ⟨.embedded,"audit-embedded",3,false⟩
  | .digest   => ⟨.writable,"digest",2,false⟩
  | .goals    => ⟨.writable,"require",3,true⟩
  | .oblige   => ⟨.writable,"oblige",4,true⟩
  | .newline  => ⟨.writable,"newline",1,false⟩
  | .append   => ⟨.writable,"append",2,false⟩
  | .flow     => ⟨.writable,"flow",3,false⟩
  | .source   => ⟨.writable,"source",3,false⟩
  | .bind     => ⟨.writable,"bind",2,false⟩

def fits (op : Op) (n : Nat) : Bool :=
  if (rule op).variadic then (rule op).words ≤ n else (rule op).words == n

def actualArgs : Op → UInt64 → Prop
  | .manifest => ProjectC.manifestArgs
  | .pin      => ProjectC.pinArgs
  | .unit     => ProjectC.unitArgs
  | .start    => ProjectC.moduleArgs
  | .audit    => ProjectC.auditArgs
  | .embedded => ProjectC.embeddedArgs
  | .digest   => ProjectC.digestArgs
  | .goals    => ProjectC.requireArgs
  | .oblige => ProjectC.obligeArgs
  | .newline  => ProjectC.newlineArgs
  | .append   => ProjectC.appendArgs
  | .flow     => ProjectC.flowArgs
  | .source   => ProjectC.sourceArgs
  | .bind     => ProjectC.bindArgs

/-- The arguments actually indexed by each handler are present, including
    a first goal for require. The capacity guard fires before args[n]. -/
def AritySafe : Prop := ∀ op n,
  (ProjectC.full n ↔ 64 ≤ n.toNat) ∧
  (actualArgs op n ↔ fits op n.toNat = true) ∧
  (actualArgs op n → 0 < (rule op).words ∧ (rule op).words ≤ n.toNat)

theorem arities : AritySafe := by
  intro op n
  refine ⟨by exact UInt64.le_iff_toNat_le,?_⟩
  cases op <;> simp [fits,rule,actualArgs,ProjectC.manifestArgs,ProjectC.pinArgs,
    ProjectC.unitArgs,ProjectC.moduleArgs,ProjectC.auditArgs,ProjectC.embeddedArgs,
    ProjectC.digestArgs,ProjectC.requireArgs,ProjectC.obligeArgs,ProjectC.newlineArgs,ProjectC.appendArgs,
    ProjectC.flowArgs,ProjectC.sourceArgs,ProjectC.bindArgs,
    ← UInt64.toNat_inj,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat] <;> omega

private def body : Op → String
  | .manifest => "manifest(p.root,args[2],args[1]);"
  | .pin => r#"project_input(args[2]);
            check_file(p.root,args[2],args[1],args[2]);"#
  | .unit => r#"unit(p.root,args[1],args[2],args[3]);
            checked+=1;"#
  | .start => r#"char *ext=strchr(args[1],'.');
            if (!ext || strcmp(ext,".lean")) reject("expected Module.lean");
            *ext=0;
            module_name(p.root,args[1]);
            strcpy(p.name,args[1]);
            join(p.source,p.root,p.name,".lean");
            p.stream=create(p.source);"#
  | .audit => r#"finish_module(&p,args,0);
            checked+=1;"#
  | .embedded => r#"finish_module(&p,args,1);
            checked+=1;"#
  | .digest => r#"check_hash(args[1]);
            strcpy(p.digest,args[1]);"#
  | .goals => "for (size_t i=2;i<n;++i) require(&p.goals,args[1],args[i]);"
  | .oblige => "oblige(&p,n,args);"
  | .newline => r#"if (fputc('\n',p.stream)==EOF) reject("project write failed");"#
  | .append => r#"project_input(args[1]);
            char *text=read_text(args[1]);
            if (fputs(text,p.stream)==EOF) reject("project write failed");
            free(text);"#
  | .flow => r#"check_name(args[1],0);
            project_input(args[2]);
            host_flow(p.stream,args[1],args[2]);"#
  | .source => r#"check_name(args[1],0);
            project_input(args[2]);
            char *text=read_text(args[2]);
            quote_literal(p.stream,args[1],text);
            free(text);"#
  | .bind => r#"project_input(args[1]);
            bind_expressions(args[1],p.stream);"#

private def clause (op : Op) : String :=
  let r := rule op
  "if (" ++ r.guard.render ++ " && !strcmp(op,\"" ++ r.keyword ++ "\") && (n" ++
    (if r.variadic then ">=" else "==") ++ toString r.words ++ ")) {\n            " ++
    body op ++ "\n        }"

private def setup := r##"static void finish_module(struct project *p,char **args,int legacy) {
    close_out(p->stream);
    p->stream=NULL;
    if (*p->digest) check_file(p->root,p->source,p->digest,p->name);
    if (legacy) embedded(p,args[1],args[2]);
    audit(p,legacy);
}

void verify_project(const char *project,const char *out) {
    char *script=read_text(project), *location=realpath(project,NULL);
    if (!location || !strrchr(location,'/')) reject("invalid project path");
    checker_path();
    char *checker=realpath(getenv("LEAN_PATH"),NULL);
    if (!checker || strlen(checker)>1000 || strchr(checker,':') || setenv("CLEAN_VERIFY_DIR",checker,1))
        reject("invalid checker directory");
    free(checker);
    if (mkdir(out,0700)) reject("need a fresh output directory %s: %s",out,strerror(errno));
    struct project p={0};
    p.root=realpath(out,NULL);
    if (!p.root || strlen(p.root)>960 || strchr(p.root,':')) reject("invalid output directory");
    strrchr(location,'/')[1]=0;
    enter(location);
    free(location);

    _Static_assert(SIZE_MAX==UINT64_MAX,"project binding requires 64-bit size_t");
    size_t checked=0;
    int first=1;
    char *lines;
    for (char *line=strtok_r(script,"\n",&lines);line;line=strtok_r(NULL,"\n",&lines)) {
        char *words, *args[64];
        size_t n=0;
        for (char *s=strtok_r(line," \t\r",&words);s;s=strtok_r(NULL," \t\r",&words)) {
            if (*s=='#') break;
            if (n>=64) reject("too many project arguments");
            args[n++]=s;
        }
        if (!n) continue;
        const char *op=args[0];
"##

private def publish := r##"else if (!p.stream) reject("invalid project directive: %s",op);
        else if (!strcmp(op,"audit")) reject("module has no obligations or invalid audit arguments");
        else if (!strcmp(op,"audit-embedded")) reject("embedded audits need a digest and no require");
        else if (*p.digest) reject("expected audit after digest");
        else reject("invalid module directive: %s",op);
        first=0;
    }
    if (p.stream || (checked==0)) reject("incomplete verification project");
    char result[LIMIT],pending[LIMIT];
    join(result,p.root,"verified","");
    join(pending,p.root,".verified","");
    FILE *f=create(pending);
    if (fprintf(f,"%zu checked units and modules\n",checked)<0) reject("project write failed");
    close_out(f);
    if (link(pending,result)) reject("cannot publish project verification");
    if (unlink(pending)) fprintf(stderr,"clean: retained receipt copy %s\n",pending);
    free(p.root);
    free(script);
}
"##

def render :=
  setup ++ "        " ++ String.intercalate " else " (program.map clause) ++ " " ++ publish

/- Helpers preceding the runner are pinned by ProjectBindings.clean.
    Elaboration only supplies the prefix witness. The equality of the
    suffix, including both audit paths, is rechecked by reduction. -/
open Lean Elab Term in
elab "helperPrefix" : term => do
  let .defnInfo info ← getConstInfo ``projectSource | throwError "missing project source"
  let .lit (.strVal text) := info.value | throwError "expected project source text"
  let [before,_] := text.splitOn "static void finish_module(" | throwError "expected one runner"
  return mkStrLit before

set_option maxRecDepth 65536 in
theorem profile : ∃ before, projectSource = before ++ render :=
  ⟨helperPrefix,rfl⟩

/-- Nonempty directive, including the keyword in its word count. A false
    outcome models a non-returning rejection in any helper on that line. -/
structure Line where
  keyword : String
  argc : UInt64
  ok : Bool

def dispatch (p : Phase) (x : Line) : Option Op :=
  program.find? fun op =>
    (rule op).guard.permits p && x.keyword == (rule op).keyword && fits op x.argc.toNat

def advance (p : Phase) : Op → Phase
  | .start => .writing false
  | .goals | .oblige => .writing true
  | .digest => .sealed p.required
  | .newline | .append | .source | .flow | .bind => p
  | _ => .idle

def execute (p : Phase) : List Line → Option (Phase × List Op)
  | [] => some (p,[])
  | x :: xs =>
    if x.argc.toNat > 64 ∨ x.ok = false then none
    else match dispatch p x with
      | none => none
      | some op =>
        match execute (advance p op) xs with
        | none => none
        | some (q,ops) => some (q,op :: ops)

/-- The legal project language. In particular, there is no production for
    modifying a sealed module, ordinary audit without a requirement,
    embedded audit without a digest, or a nested unit or module. -/
inductive Step : Phase → Op → Phase → Prop
  | manifest : Step .first .manifest .idle
  | pin : p.opened = false → Step p .pin .idle
  | unit : p.opened = false → Step p .unit .idle
  | start : p.opened = false → Step p .start (.writing false)
  | goals : Step (.writing r) .goals (.writing true)
  | oblige : Step (.writing r) .oblige (.writing true)
  | digest : Step (.writing r) .digest (.sealed r)
  | write : op ∈ [.newline,.append,.source,.flow,.bind] →
      Step (.writing r) op (.writing r)
  | audit : Step (.writing true) .audit .idle
  | pinnedAudit : Step (.sealed true) .audit .idle
  | embedded : Step (.sealed false) .embedded .idle

inductive Legal : Phase → List Line → List Op → Phase → Prop
  | done : Legal p [] [] p
  | next : x.ok = true → x.argc.toNat ≤ 64 → x.keyword = (rule op).keyword →
      actualArgs op x.argc → Step p op q → Legal q rest os last →
      Legal p (x :: rest) (op :: os) last

private theorem step {p : Phase} {op : Op}
    (allow : (rule op).guard.permits p = true) : Step p op (advance p op) := by
  cases op <;> cases p <;> simp [Guard.permits,Phase.opened,Phase.pinned,Phase.required,
    rule] at allow <;> try contradiction
  all_goals first | subst_vars; constructor; done
                  | constructor; rfl
                  | apply Step.write; simp
                  | cases allow

def SequenceSafe : Prop := ∀ p lines q ops,
  execute p lines = some (q,ops) → Legal p lines ops q

theorem sequence : SequenceSafe := by
  intro p lines
  induction lines generalizing p with
  | nil =>
    intro q ops h
    simp only [execute,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .done
  | cons x xs ih =>
    intro q ops h
    rw [execute] at h
    split at h
    · contradiction
    next passed =>
      obtain ⟨size,ok⟩ := not_or.mp passed
      cases selected : dispatch p x with
      | none => simp [selected] at h
      | some op =>
        obtain ⟨⟨allowed,keyword⟩,arity⟩ :
            ((rule op).guard.permits p = true ∧ x.keyword = (rule op).keyword) ∧
            fits op x.argc.toNat = true := by
          simpa only [Bool.and_eq_true,beq_iff_eq] using List.find?_some selected
        cases rest : execute (advance p op) xs with
        | none => simp [selected,rest] at h
        | some pair =>
          obtain ⟨last,os⟩ := pair
          simp only [selected,rest,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          exact .next (by simpa using ok) (by omega) keyword
            ((arities op x.argc).2.1.mpr arity) (step allowed) (ih _ _ _ rest)

/-- Count only returned builds and audits. The three increments are the
    exact unsigned expressions emitted by the CLean binder. -/
def bump (n : UInt64) : Op → UInt64
  | .unit => ProjectC.countUnit n
  | .audit => ProjectC.countAudit n
  | .embedded => ProjectC.countEmbedded n
  | _ => n

def verify (xs : List Line) : Option (List Op × UInt64) :=
  match execute .first xs with
  | none => none
  | some (q,ops) =>
    let n := ops.foldl bump 0
    if q.opened || n == 0 then none else some (ops,n)

private theorem balance {p q : Phase} {xs : List Line} {ops : List Op}
    (h : Legal p xs ops q) :
    ops.length = xs.length ∧
    p.opened.toNat + ops.count .start =
      ops.count .audit + ops.count .embedded + q.opened.toNat := by
  induction h with
  | done => simp
  | @next op p q _ _ _ _ _ _ _ _ change _ ih =>
    refine ⟨by simp [ih.1],?_⟩
    have one : p.opened.toNat + (if op == .start then 1 else 0) =
        (if op == .audit then 1 else 0) + (if op == .embedded then 1 else 0) +
        q.opened.toNat := by
      cases change with
      | write writable =>
        simp at writable
        rcases writable with rfl|rfl|rfl|rfl|rfl <;> rfl
      | pin closed | unit closed | start closed => rw [closed]; rfl
      | _ => rfl
    simp only [List.count_cons]
    omega

private theorem counted (ops : List Op) (n : UInt64)
    (room : n.toNat + ops.length < 2^64) :
    (ops.foldl bump n).toNat =
      n.toNat + ops.count .unit + ops.count .audit + ops.count .embedded := by
  induction ops generalizing n with
  | nil => simp
  | cons op ops ih =>
    have inc : (bump n op).toNat = n.toNat + (if op == .unit then 1 else 0) +
        (if op == .audit then 1 else 0) + (if op == .embedded then 1 else 0) ∧
        (bump n op).toNat ≤ n.toNat + 1 := by
      have fits : n.toNat + 1 < 2^64 := by simp only [List.length_cons] at room; omega
      cases op <;> simp [bump,ProjectC.countUnit,ProjectC.countAudit,ProjectC.countEmbedded,
        UInt64.toNat_add,Nat.mod_eq_of_lt fits]
    simp only [List.length_cons] at room
    rw [List.foldl_cons,ih _ (by omega)]
    simp only [List.count_cons]
    omega

/-- The text reader caps scripts at 4 MiB. Every nonempty directive
    consumes at least one byte. Thus the 64-bit counter cannot wrap.
    Every issued receipt counts all units and all started modules once.
    Legal supplies the stronger prefix-by-prefix pairing of module
    starts with successful, correctly guarded audits. -/
def ReceiptSafe : Prop :=
  (∀ n, ProjectC.noneChecked n ↔ n = 0) ∧
  ∀ xs ops n, xs.length ≤ 4*1024*1024 → verify xs = some (ops,n) →
    (∃ q, Legal .first xs ops q ∧ q.opened = false) ∧
    0 < n.toNat ∧ n.toNat = ops.count .unit + ops.count .start ∧
    ops.count .start = ops.count .audit + ops.count .embedded

theorem receipt : ReceiptSafe := by
  refine ⟨fun _ => Iff.rfl,?_⟩
  intro xs ops n size accepted
  unfold verify at accepted
  cases run : execute .first xs with
  | none => simp [run] at accepted
  | some pair =>
    obtain ⟨q,os⟩ := pair
    simp only [run] at accepted
    split at accepted
    · contradiction
    next good =>
      simp only [Option.some.injEq,Prod.mk.injEq] at accepted
      obtain ⟨rfl,rfl⟩ := accepted
      simp only [Bool.or_eq_true,beq_iff_eq,not_or,Bool.not_eq_true] at good
      have legal := sequence _ _ _ _ run
      have eq := balance legal
      have total := counted os 0 (by rw [UInt64.toNat_zero]; omega)
      have nonzero := mt UInt64.toNat_inj.mp good.2
      simp only [show Phase.first.opened = false from rfl,good.1,Bool.toNat_false,UInt64.toNat_zero] at eq total nonzero
      exact ⟨⟨q,legal,good.1⟩,by omega,by omega,by omega⟩

structure Certified (src : String) : Prop where
  runner : ∃ before, src = before ++ render
  arguments : AritySafe
  order : SequenceSafe
  complete : ReceiptSafe

theorem certified : Certified projectSource :=
  ⟨profile,arities,sequence,receipt⟩

end CLean.Project
