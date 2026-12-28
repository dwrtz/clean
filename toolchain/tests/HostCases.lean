import HostProof

open Lean Elab Command CLean.Flow CLean.Host

/-- Reparse the installed C, with exactly one source edit per case. Do not
    rely on the binding digests to reject any of the following mutations. -/
private def mutation (src old replacement : String) (policy : Policy) :
    CommandElabM _root_.Unit := do
  unless (src.splitOn old).length == 2 do throwError "expected unique site: {old}"
  let .ok u := Reader.read (src.replace old replacement) | throwError "mutation failed to parse: {old}"
  if covers u policy then throwError "unsafe path accepted: {old}"

run_cmd do
  mutation frontendFlowSource "expect(audit,spec);" "if (audit->count) expect(audit,spec);" front
  mutation loopsFlowSource "emit_lean(out,&k);" "if (count) emit_lean(out,&k);" loops
  mutation procFlowSource "block(&p,1);" "if (p.nfunctions) block(&p,1);" proc
  mutation bindFlowSource "check_context(context,expected);"
    "if (inputs) check_context(context,expected);" binder
  mutation driverFlowSource "prove(spec,dest(\"audit.log\"),goals,module);"
    "if (module) prove(spec,dest(\"audit.log\"),goals,module);" driver
  mutation projectFlowSource "close_out(p->stream);" "if (legacy) close_out(p->stream);" project
  mutation machineFlowSource "audit_log(tmp,log,&goals);" "if (linked) audit_log(tmp,log,&goals);" machine
  mutation bootstrapFlowSource "compare(second,first);" "if (machine) compare(second,first);" bootstrap
  mutation bootstrapFlowSource "seal(src,out);" "while (machine) seal(src,out);" bootstrap
  mutation flowFlowSource "flow_scan(&p,text);" "if (*text) flow_scan(&p,text);" extractor

run_cmd do
  for invocation in ["publish(x,y)", "install(x,y,z)", "rename(x,y)", "execvp(x,y)",
                     "system(x)", "log_status(fork())", "x && link(a,b)"] do
    let src := "void extra(void) { " ++ invocation ++ "; }"
    let .ok u := Reader.read src | throwError "failed to parse {invocation}"
    if scope u (allowed "driver") then throwError "unexpected authority for {invocation}"
  for src in ["void f(int a[(publish(),1)]) { (void)a; }",
              "typedef int compare; void f(void) { compare (x); (void)x; publish(); }",
              "void f(void) { typedef int compare; compare (x); (void)x; publish(); }"] do
    if let .ok _ := Reader.read src then throwError "accepted hidden effect or declaration: {src}"
  let .ok terminal := Reader.read "void f(void) { exit(0); }" | throwError "missing terminal"
  if scope terminal (fun _ f => f != "exit") then throwError "terminal effect disappeared"
  for body in ["goto out;", "(publish)(a,b);", "fn->call();", "(*f)(x);",
               "if (x) {", "setjmp(ctx);", "asm(\"nop\");", "/*", "return ({ x; });"] do
    if let .ok _ := Reader.read ("void f(void) { " ++ body ++ " }") then
      throwError "accepted unsupported statement: {body}"

namespace HostCases

/-- Chain two ordering properties, retaining multiplicity and order even
    when other events intervene. Apply this backwards from publication. -/
theorem prepend {c : Code} {xs rest : List String} {e : Exit}
    {a b : String} {n : Nat} (run : Run c xs e) (ok : accepts ⟨a,n,some b⟩ c)
    (seen : List.Sublist (b :: rest) xs) :
    List.Sublist (List.replicate n a ++ b :: rest) xs := by
  obtain ⟨front,back,rfl,mem,later⟩ := List.cons_sublist_iff.mp seen
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
  rw [List.append_assoc, List.cons_append] at run ⊢
  have earlier := List.replicate_sublist_iff.mpr (before ok run)
  exact earlier.append (List.cons_sublist_cons.mpr (later.trans (List.sublist_append_right _ _)))

/-- An independent consumer of the original tree. The required chain
    remains fixed even if the self-project's policy list is weakened. -/
theorem published {c : Code} (fn : bootstrapFlow.lookup "clean_bootstrap" = some c)
    {xs : List String} {e : Exit} (run : Run c xs e) (success : e = .normal ∨ e = .returned) :
    List.Sublist ["snapshot","build_checker","stage","stage","compare","compare","publish"] xs := by
  have orders : rules bootstrapFlow "clean_bootstrap"
      [gate "snapshot" "build_checker", gate "build_checker" "stage",
       gate "stage" "compare" 2, gate "compare" "publish" 2, finish "publish"] := by
    decide +kernel
  obtain ⟨body,select,ok⟩ := evidence orders
  have eq := Option.some.inj (select.symm.trans fn)
  subst body
  have last : List.Sublist ["publish"] xs :=
    List.replicate_sublist_iff.mpr
      (completed (ok (finish "publish") (by simp)) run success)
  have compared := prepend run (ok (gate "compare" "publish" 2) (by simp)) last
  have staged : List.Sublist ["stage","stage","compare","compare","publish"] xs :=
    prepend run (ok (gate "stage" "compare" 2) (by simp)) (rest := ["compare","publish"]) compared
  have built : List.Sublist ["build_checker","stage","stage","compare","compare","publish"] xs :=
    prepend run (ok (gate "build_checker" "stage") (by simp)) staged
  exact prepend run (ok (gate "snapshot" "build_checker") (by simp)) built

end HostCases
