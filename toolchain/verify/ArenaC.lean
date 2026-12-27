import ArenaOps
import Names

namespace CLean.ArenaC
open Arena

def source (cap : Nat) := render cap ++ Names.source ++ "#endif\n"

/-- A certificate specializes the bounded storage profile to the actual C
    header. Safety applies even to a malformed count or invalid child.
    Success of a complete traversal additionally requires a live root in a
    well-formed prefix. Callbacks are observers of that immutable prefix. -/
structure Certified (text : String) (cap : Nat) : Prop where
  exactSource : text = source cap
  representable : Capacity cap
  names : Names.Certified Names.source
  empty : ∀ s : State cap, Valid (reset s)
  writes : ∀ (s : State cap) n, StoreSafe s n (append s n)
  preserves : ∀ (s : State cap) n, Valid s → Valid (append s n).2
  reads : ∀ (s : State cap) i n, lookup s i = some n →
    permittedGet s i ∧ i < cap ∧ ∃ j : Fin cap, j.val = i ∧ s.nodes j = n
  written : ∀ (s : State cap) n, permittedStore s n →
    lookup (append s n).2 (append s n).1 = some n
  stable : ∀ (s : State cap) n i limit, i < s.used.toNat →
    traverse (append s n).2 i limit = traverse s i limit
  bounded : ∀ (s : State cap) i limit, Safe s limit (traverse s i limit)
  decreases : ∀ (s : State cap) i limit, limit ≤ i → traverse s i limit = failed
  order : ∀ (s : State cap) i limit, (traverse s i limit).ok = true →
    Trace s i (traverse s i limit).events
  complete : ∀ (s : State cap) i, Valid s → i < s.used.toNat → (traverse s i cap).ok = true

theorem certify {text : String} {cap : Nat} (hc : Capacity cap) (matchesHeader : text = source cap) :
    Certified text cap where
  exactSource := matchesHeader
  representable := hc
  names := Names.certified
  empty := reset_valid
  writes s n := by rw [append_eq]; exact store_safe hc s n
  preserves s n hs := by rw [append_eq]; exact store_preserves hc hs n
  reads s i n h := by rw [lookup_eq] at h; exact get_safe h
  written s n h := by rw [lookup_eq, append_eq]; exact store_read hc h
  stable s n i limit hi := by
    rw [append_eq, traverse_eq, traverse_eq]
    exact walk_stable hc s n hi
  bounded s i limit := by rw [traverse_eq]; exact walk_safe s i limit
  decreases s i limit h := by rw [traverse_eq]; exact walk_rank s h
  order s i limit := by rw [traverse_eq]; exact walk_trace
  complete s i hs hi := by
    rw [traverse_eq]
    exact walk_complete hs hi (Nat.lt_of_lt_of_le hi hs.1)

end CLean.ArenaC
