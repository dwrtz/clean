namespace Dispatch
-- Extracted from the typed Clang AST of decide in runtime/dispatch.c.
def extracted (cap age ready oldest now : UInt64) (drain : Bool) : Decision :=
  if ((cap = (0 : UInt64)) ∨ ((64 : UInt64) < cap)) then ⟨(0 : UInt64).toNat,(0 : UInt64).toNat,.invalid⟩ else
  if (ready = (0 : UInt64)) then ⟨(0 : UInt64).toNat,(0 : UInt64).toNat,.idle⟩ else
  if (now < oldest) then ⟨(0 : UInt64).toNat,(0 : UInt64).toNat,.invalid⟩ else
  if (cap ≤ ready) then ⟨cap.toNat,(0 : UInt64).toNat,.full⟩ else
  if drain then ⟨ready.toNat,(0 : UInt64).toNat,.drain⟩ else
  let room := ((18446744073709551615 : UInt64) - oldest)
  let limit := (if (age < room) then age else room)
  let elapsed := (now - oldest)
  if (limit ≤ elapsed) then ⟨ready.toNat,(0 : UInt64).toNat,.age⟩ else
  ⟨(0 : UInt64).toNat,(limit - elapsed).toNat,.wait⟩

theorem extracted_exact (cap age ready oldest now : UInt64) (drain : Bool) :
    extracted cap age ready oldest now drain =
      decidePoll ⟨cap.toNat,age.toNat⟩ ready.toNat oldest.toNat now.toNat drain := by
  exact exact_word cap age ready oldest now drain
end Dispatch
