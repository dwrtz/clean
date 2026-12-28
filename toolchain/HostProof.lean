/- All control trees above come from the public flow directive. Use
   separate policies for functions with the same name in different units. -/
namespace CLean.Host
open Flow

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def gate (pre target : String) (n : Nat := 1) : Rule := ⟨pre,n,some target⟩
def finish (pre : String) (n : Nat := 1) : Rule := ⟨pre,n,none⟩
abbrev Policy := List (String × List Rule)

def covers (u : Flow.Unit) (p : Policy) : Bool :=
  p.all fun (fn,rs) => rules u fn rs

def driver : Policy := [
  ("prove", [gate "finish" "run", gate "run" "audit_log", finish "audit_log"]),
  ("scalar_translation", [gate "translate" "run", gate "run" "prove", finish "prove"]),
  ("loop_translation", [gate "translate_loops" "prove", finish "prove"]),
  ("proc_translation", [gate "translate_proc" "prove", finish "prove"]),
  ("build", [gate "check_statements" "prove", gate "prove" "compile",
    gate "compile" "require_equal" 2, gate "require_equal" "rename",
    gate "require_equal" "run", finish "require_equal"]),
  ("arena", [gate "prove" "run", gate "run" "rename", finish "prove"]),
  ("parser_profile", [finish "prove"]),
  ("build_unit", [gate "new_dir" "build", finish "build"]),
  ("run", [gate "fflush" "wait_success", finish "wait_success"])]

def bootstrap : Policy := [
  ("clean_bootstrap", [gate "snapshot" "build_checker", gate "build_checker" "stage",
    gate "stage" "compare" 2, gate "compare" "publish" 2, finish "publish"]),
  ("stage", [gate "command" "seal" 3, gate "require_equal" "seal" 2, gate "seal" "link_stage",
    gate "link_stage" "machine_unit", gate "machine_unit" "machine_copy",
    gate "machine_copy" "verify_policy", finish "link_stage"]),
  ("seal", [finish "check_release"]),
  ("check_release", [gate "run" "audit_log", finish "audit_log"]),
  ("verify_policy", [gate "procedure_bytes" "check_release", gate "check_release" "rename",
    finish "check_release"]),
  ("publish", [finish "install"]), ("link_stage", [finish "run"])]

def project : Policy := [
  ("unit", [gate "module_name" "build_unit", gate "build_unit" "copy_file", finish "copy_file"]),
  ("finish_module", [gate "close_out" "audit", finish "audit"]),
  ("audit", [gate "run" "audit_log", finish "audit_log"]),
  ("verify_project", [gate "checker_path" "link", gate "close_out" "link", finish "close_out"])]

def machine : Policy := [
  ("check", [gate "collect" "run", gate "run" "audit_log", gate "audit_log" "rename",
    finish "audit_log"]),
  ("machine_copy", [gate "compare_objects" "check", finish "check"]),
  ("machine_simd", [gate "pack" "compare_objects" 2, gate "compare_objects" "check", finish "check"]),
  ("prepare_copy", [gate "outline" "compare_objects" 2, finish "compare_objects"]),
  ("prepare_proc", [gate "outline" "compare_objects" 2, finish "compare_objects"]),
  ("procedure_bytes", [gate "compare_objects" "collect", gate "collect" "compare_linked"])]

def front : Policy := [
  ("begin_function", [gate "expect" "cl_reset", gate "cl_reset" "fprintf", finish "expect"]),
  ("translate", [finish "program"])]
def loops : Policy := [("translate_loops", [gate "contract" "signature", gate "signature" "body",
  gate "body" "expect", gate "expect" "emit_lean", gate "emit_lean" "emit_c"])]
def proc : Policy := [("translate_proc", [gate "state_decl" "block", gate "block" "expect",
  finish "state_decl"])]
def binder : Policy := [("check_context", [finish "wait_success"]),
  ("bind_expressions", [gate "check_context" "fwrite", finish "check_context",
  finish "free" 3])]
def extractor : Policy := [("host_flow", [gate "flow_scan" "flow_stmt", finish "flow_scan",
  finish "free" 2])]

def allPolicies := [(driverFlow,driver),(bootstrapFlow,bootstrap),(projectFlow,project),
  (machineFlow,machine),(frontendFlow,front),(loopsFlow,loops),(procFlow,proc),
  (bindFlow,binder),(flowFlow,extractor)]

def checked := allPolicies.all fun (u,p) => covers u p

/-- Avoid counting a typo or removal of a guarded operation as a
    successful ordering check just because its target never occurs. -/
def present (body : Code) (name : String) := !(permits (· != name) body)
def mentions (u : Flow.Unit) (p : Policy) : Bool :=
  p.all fun (name,rs) =>
    match u.lookup name with
    | none => false
    | some body => rs.all fun r => present body r.prior && r.target.all (present body)

def sites := allPolicies.all fun (u,p) => mentions u p

theorem listed : sites = true := by decide +kernel

theorem gates : checked = true := by decide +kernel

theorem paths {u : Flow.Unit} {p : Policy} (unit : (u,p) ∈ allPolicies)
    {fn : String} {rs : List Rule} (policy : (fn,rs) ∈ p) :
    ∃ body, u.lookup fn = some body ∧ ∀ r ∈ rs, ∀ {xs e}, Run body xs e → Safe r 0 xs e := by
  have h : covers u p := List.all_eq_true.mp gates (u,p) unit
  obtain ⟨body,eq,rules⟩ := evidence (u := u) (name := fn) (rs := rs)
    (List.all_eq_true.mp h (fn,rs) policy)
  exact ⟨body,eq,fun r hr _ _ run => sound (rules r hr) run⟩

/-- This policy covers every extracted function, including the extractor
    itself. Unit identity disambiguates static functions in different files. -/
def allowed (file caller callee : String) : Bool :=
  if callee == "publish" then file == "bootstrap" && caller == "clean_bootstrap"
  else if callee == "install" then file == "bootstrap" && caller == "publish"
  else if callee == "link_stage" then file == "bootstrap" && caller == "stage"
  else if callee == "execvp" then file == "driver" && caller == "run"
  else if callee == "execlp" then file == "bind" && caller == "check_context"
  else if callee == "fork" then (file == "driver" && caller == "run") ||
    (file == "bind" && caller == "check_context")
  else if callee == "link" then file == "project" && caller == "verify_project"
  else if callee == "symlink" then file == "bootstrap" && ["alias","publish"].contains caller
  else if callee == "rename" then
    (file == "bootstrap" && ["alias","publish","stage","verify_policy"].contains caller) ||
    (file == "driver" && ["build","arena"].contains caller) ||
    (file == "machine" && caller == "check")
  else !["system","popen","execl","execle","execv","execve","execvpe","posix_spawn",
          "posix_spawnp","vfork","renameat","renameat2","linkat","symlinkat"].contains callee

def units := [("driver",driverFlow),("bootstrap",bootstrapFlow),("project",projectFlow),
  ("machine",machineFlow),("frontend",frontendFlow),("loops",loopsFlow),("proc",procFlow),
  ("bind",bindFlow),("flow",flowFlow),("process",processFlow)]

def boundaries := units.all fun (file,u) => scope u (allowed file)

theorem authority : boundaries = true := by decide +kernel

theorem confined {file : String} {u : Flow.Unit} (unit : (file,u) ∈ units)
    {caller : String} {body : Code} (fn : (caller,body) ∈ u)
    {xs : List String} {e : Exit} (run : Run body xs e) :
    ∀ f ∈ xs, allowed file caller f := by
  have h : scope u (allowed file) := List.all_eq_true.mp authority (file,u) unit
  exact scope_sound h fn run

end CLean.Host
