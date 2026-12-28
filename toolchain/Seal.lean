/- The bootstrap supplies the imports and file contents. Each string below
   is read back from the staging directory used for the final link. -/
namespace Release
open CLean

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

-- Independently re-read each staged source, even if the generator were to
-- omit or misdirect a replay command in the proposed HostProof module.
run_cmd CLean.Flow.replay actualDriver driverFlow
run_cmd CLean.Flow.replay actualBootstrap bootstrapFlow
run_cmd CLean.Flow.replay actualProjectC projectFlow
run_cmd CLean.Flow.replay actualFrontend frontendFlow
run_cmd CLean.Flow.replay actualLoops loopsFlow
run_cmd CLean.Flow.replay actualProc procFlow
run_cmd CLean.Flow.replay actualBind bindFlow
run_cmd CLean.Flow.replay actualMachine machineFlow
run_cmd CLean.Flow.replay actualFlow flowFlow
run_cmd CLean.Flow.replay actualProcess processFlow

structure Verified : Prop where
  scalar : Visitor.Complete actualScalar actualTags actualTree actualC actualLean
    Scalar.Translation.termBytes Scalar.Translation.program
  arithmetic : ∀ abi, CScalar.Program abi Scalar.Translation.program actualC
  bytes : Loops.Certified actualBytes actualBytesC Bytes.Translation.program
  policy : Proc.Certified actualPolicy actualPolicyC Policy.Translation.program
  visitor : VisitorSource.Certified actualFrontend
  hosts : actualFrontend = frontendFlowSource ∧ actualDriver = driverFlowSource ∧
    actualBootstrap = bootstrapFlowSource ∧ actualLoops = loopsFlowSource ∧
    actualProc = procFlowSource ∧ actualProjectC = projectFlowSource ∧
    actualBind = bindFlowSource ∧ actualMachine = machineFlowSource ∧ actualFlow = flowFlowSource ∧
    actualProcess = processFlowSource ∧ actualProcess = processSource ∧
    actualInternal = internalSource ∧ actualChecked = checkedSource
  controls : Host.checked = true ∧ Host.boundaries = true ∧ Host.sites = true
  guards : actualDriver = driverHost ∧ actualBootstrap = bootstrapHost ∧ actualLoops = loopHost ∧
    actualProc = procHost ∧ actualBind = bindHost
  project : Project.Certified actualProjectC
  driver : Driver.Verified
  frontendBounds : Front.Bounds
  frontendProgress : Front.Progress
  elfReader : Elf.Reader.Certified actualMachine Scalar.cl_room
  parser : ParserControl.Certified actualCursor actualParser
  arena : ArenaC.Certified actualArena 512
  files : actualStream = Streams.profileText
  installer : actualInstall = Install.render Install.script
  parserText : actualAudit = AuditProof.renderer
  reports : ∀ ns text, AuditProof.checkLines ns text ↔ AuditProof.Printed ns text
  decisions : Self.Decisions
  replay : ∃ f, SelfParser.replay = some f ∧ NativeParse.FileCorrect actualScalar f ∧
    f.functions = Scalar.Translation.program ∧ f.labels = actualTags ∧
    Accepted actualScalar f.labels actualTree actualC actualLean f.functions
  emitted : ∃ f, SelfParser.replay = some f ∧ f.labels = actualTags ∧
    Emitter.streams f = ⟨actualC, actualLean, actualTree, Scalar.Translation.termBytes⟩

theorem verified : Verified :=
  ⟨Self.translations.1, Scalar.Translation.c17, Self.translations.2.1, Self.translations.2.2,
    Emitter.bound,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, ⟨Host.gates,Host.authority,Host.listed⟩,
    ⟨rfl,rfl,rfl,rfl,rfl⟩, Project.certified, Driver.verified, Front.capacity, Front.descent,
    Elf.Reader.certify actualMachine rfl Self.decisions.capacity,
    SelfParser.profile.1, SelfParser.profile.2, Streams.profile, Install.profile, AuditProof.profile,
    AuditProof.transcript, Self.decisions, SelfParser.self, Emitter.replay⟩

end Release
