module

public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.Rings.R_98.Def
public import Mathlib.RingTheory.RegularLocalRing.Polynomial

@[expose] public section

namespace DartLean

/-- `ℚ[x_1, …, x_n]` is a regular ring (`PROP_000116`): Mathlib's `IsRegularRing` instance for
`MvPolynomial` over a field (regularity ascends to polynomial rings). -/
@[dart_ring_property]
theorem P_116_R_98 (prm : R_98.Param) : P_116 (R_98 prm) := by
  dsimp [P_116, R_98]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  infer_instance

end DartLean
