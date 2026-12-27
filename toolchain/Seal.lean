/- The bootstrap supplies the imports and file contents. Each string below
   is read back from the staging directory used for the final link. -/
namespace Release
open CLean

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

structure Verified : Prop where
  scalar : Visitor.Complete actualScalar actualTags actualTree actualC actualLean
    Scalar.Translation.termBytes Scalar.Translation.program
  arithmetic : ∀ abi, CScalar.Program abi Scalar.Translation.program actualC
  bytes : Loops.Certified actualBytes actualBytesC Bytes.Translation.program
  policy : Proc.Certified actualPolicy actualPolicyC Policy.Translation.program
  visitor : VisitorSource.Certified actualFrontend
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
    Emitter.bound, SelfParser.profile.1, SelfParser.profile.2, Streams.profile, Install.profile, AuditProof.profile,
    AuditProof.transcript, Self.decisions, SelfParser.self, Emitter.replay⟩

end Release
