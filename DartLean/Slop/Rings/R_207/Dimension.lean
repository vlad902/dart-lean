module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_207.Properties
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- DART's `DIM_000001` (Krull dimension) for `RING_000207`: `2`, by
`MvPolynomial.ringKrullDim_of_isNoetherianRing` (`dim ℚ[x, y] = dim ℚ + 2`). -/
@[dart_ring_fact]
theorem R_207_krullDim_eq : ringClassicalKrullDim R_207 = 2 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  dsimp [R_207]
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

end DartLean
