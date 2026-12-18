module

public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.Injectivity.InjectiveDirectlyFiniteStablyFinite
public import DartLean.Slop.Injectivity.BilateralFIHull

@[expose] public section

namespace DartLean

/-! # Bilateral FI-injectivity implies stable finiteness

Bilateral FI-injectivity makes the regular module's injective hull directly finite,
which implies stable finiteness of the ring. No published source for this implication is known. -/

/-- A ring that is FI-injective on both sides is stably finite. -/
@[dart_ring_theorem]
theorem T_102308 {R : Type*} [Ring R] : P_108.left R ∧ P_108.right R → P_42 R := by
  rintro ⟨hl, hr⟩
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  exact InjectiveStablyFinite.isStablyFiniteRing_of_modDF hhull
    (BilateralFI.modDF_hull hl hr hhull)

end DartLean
