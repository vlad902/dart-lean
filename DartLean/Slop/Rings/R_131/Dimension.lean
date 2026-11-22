module

public import DartLean.Slop.Rings.R_131.Properties
public import DartLean.Slop.Rings.R_131.Def
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.RingTheorems.T_597
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.EReal.Inv

@[expose] public section

open MvPolynomial

namespace DartLean

/-- DART's recorded Krull dimension `1` for `RING_000131`, discharged by
`R_131.ringKrullDim_eq_one`. -/
@[dart_ring_fact]
theorem R_131_krullDim_eq : ringClassicalKrullDim R_131 = 1 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (R_131.ringKrullDim_eq_one)

/-- `R_131` is not regular: regular ⟹ J-0 (`T_597`), and `R_131` is not J-0. -/
@[dart_ring_property]
theorem not_P_116_R_131 : ¬ P_116 R_131 := fun h => not_P_142_R_131 (T_597 h)

/-- DART `DIM_000005` for `RING_000131`: **`∞`** (Noetherian, so `w.gl.dim = gl.dim`). -/
@[dart_ring_fact]
theorem R_131_weakGlobalDim_eq : weakGlobalDim R_131 = ⊤ := by
  have : IsNoetherianRing R_131 := P_64_left_R_131
  exact weakGlobalDim_eq_top_of_not_P_116 not_P_116_R_131

end DartLean
