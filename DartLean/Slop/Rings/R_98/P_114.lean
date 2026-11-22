module

public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.Rings.R_98.Def

@[expose] public section

namespace DartLean

/-- **DART `PROP_000114` (UFD) for `RING_000098`**: DART's own reason is *"It is a polynomial ring
over a UFD"* — `ℚ` is a field, hence a UFD, and Mathlib's `MvPolynomial.uniqueFactorizationMonoid`
instance carries that over to `ℚ[x_1,…,x_n]`. -/
@[dart_ring_property]
theorem P_114_R_98 (prm : R_98.Param) : P_114 (R_98 prm) := by
  dsimp [P_114]
  unfold R_98
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end DartLean
