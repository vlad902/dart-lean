module

public import DartLean.Slop.RingTheorems.T_361

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000288`: *"ring is local complete intersection ===> ring is Gorenstein"*.

`P_129`/`P_121` are both `SymmetricRingProperty`s (`commutative_only`/`symmetric` true in DART,
`variety = 0`), applied directly to `R` with no `.left`/`.right` bookkeeping needed.

This is exactly the "Gorenstein" half of `T_361` (`LOG_000361`, *"ring is local complete
intersection ===> ring is Gorenstein AND ring is local"*) — `T_361` already proves the conjunction
`P_121 R ∧ P_23 R`; this rule is just its first projection. -/
@[dart_ring_theorem]
theorem T_288 : P_129 R → P_121 R := fun h ↦ (T_361 h).1

end DartLean
