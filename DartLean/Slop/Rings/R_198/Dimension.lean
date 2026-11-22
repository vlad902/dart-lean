module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_198.Def
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- **`#R_198 = 𝔠`** (DART `DIM_000003`): `ℍ[X]` has the cardinality of `ℍ`, which is that of `ℝ`. -/
@[dart_ring_fact]
theorem R_198_card_eq : Cardinal.mk R_198 = Cardinal.continuum := by
  change Cardinal.mk (Polynomial (Quaternion ℝ)) = _
  rw [mk_polynomial_eq_of_infinite, mk_quaternion_real]

/-- **DART's `DIM_000001` for `RING_000198`: `1`.**  `ℍ[X]`: `0 ⊊ (X)` is a chain of primes, and
every nonzero prime contains a monic polynomial, so its quotient is a finite-dimensional
`ℝ`-algebra, hence Artinian, and the prime is maximal
(`ringClassicalKrullDim_polynomial_divisionRing`). -/
@[dart_ring_fact]
theorem R_198_krullDim_eq : ringClassicalKrullDim R_198 = 1 :=
  ringClassicalKrullDim_polynomial_divisionRing ℝ (D := Quaternion ℝ)

end DartLean
