module

public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_60.Countable
public import DartLean.Slop.Dimension.AlmostDedekindDimOne
public import DartLean.Slop.Rings.R_60.WeakGlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.WeakGlobalDimColonLoop

@[expose] public section

open Cardinal

namespace DartLean

/-- **`RING_000060` has cardinality `ℵ₀`** (`DIM_000003`).  It is countable (`R_60.countable`)
and infinite, being a domain with a nonzero non-unit (`not_P_2_R_60`). -/
@[dart_ring_fact]
theorem R_60_card_eq (prm : R_60.Param) : Cardinal.mk (R_60 prm) = ℵ₀ := by
  have : Infinite (R_60 prm) := CardFam.infinite_of_ne_zero_not_isUnit
    (R_60.algebraMap_witness_ne_zero prm) (R_60.algebraMap_witness_not_isUnit prm)
  exact Cardinal.mk_eq_aleph0 _

/-- **`ringKrullDim R_60 = 1`** (`DIM_000001`): Grams' domain has exactly two primes, `0` and
the maximal ideal (`R_60.dimensionLEOne`: `k[M]` is integral over `k[X]`, so every nonzero prime
contains `X`, and every positive monomial has a power divisible by `X`), and it is not a field. -/
@[dart_ring_fact]
theorem R_60_krullDim_eq (prm : R_60.Param) : ringClassicalKrullDim (R_60 prm) = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have := R_60.dimensionLEOne (prm := prm)
  exact AlmostDedekindDim.ringKrullDim_eq_one_of_krullDimLE_one R_60.not_isField

/-- **`w.gl.dim R_60 = ∞`** (`DIM_000005`): with `a = X^{1/p₀}`, `b = X^{1/2}`, the cusp
`⟨1/p₀, 1/2⟩ ⊆ M` gives `(a) : b = (a, b)` and `(a, b)` is not flat, so `R ⧸ (a, b)` has
infinite flat dimension (`ColonLoop.weakGlobalDim_eq_top_of_colon_pair`). -/
@[dart_ring_fact]
theorem R_60_weakGlobalDim_eq (prm : R_60.Param) : weakGlobalDim (R_60 prm) = ⊤ :=
  ColonLoop.weakGlobalDim_eq_top_of_colon_pair
    (mem_nonZeroDivisors_of_ne_zero R_60.aR_ne_zero) R_60.colon
    (ColonLoop.not_flat_span_pair_of_not_dvd R_60.not_a_dvd_b R_60.not_b_dvd_a)

/-- **`gl.dim R_60 = ∞`** (`DIM_000004`, left). -/
@[dart_ring_fact]
theorem R_60_globalDimension_eq (prm : R_60.Param) : globalDimension.{0} (R_60 prm) = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top (R_60_weakGlobalDim_eq prm)

end DartLean
