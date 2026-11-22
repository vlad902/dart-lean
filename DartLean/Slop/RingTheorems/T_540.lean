module

public import DartLean.Slop.RingProperties.P_175.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000540`: *"ring is local `===>` ring is NOT ?-ring."*

Both `P_23` (local) and `P_175` (DART's "?-ring") are `SymmetricRingProperty`s, so both sides are
applied to `R` directly (DART side code `0` on both).

The rule is true by construction: DART's own definition of a "?-ring" (`PROP_000175`) lists
*"`R` is not local"* as its fourth defining clause, so `P_175 R` already contains `¬ IsLocalRing R`
as a conjunct and the implication is a projection. Nothing about the other three clauses
(arithmetical; a unique nonzero minimal prime that is uniserial; `R/P` an h-local domain) is
used. -/
@[dart_ring_theorem]
theorem T_540 : P_23 R → ¬ P_175 R := by
  dsimp [P_23, P_175]
  intro hloc hc
  obtain ⟨_hcomm, h⟩ := hc
  exact h.2.2 hloc

end DartLean
