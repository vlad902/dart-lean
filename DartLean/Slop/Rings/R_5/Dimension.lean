module

public import DartLean.Slop.Rings.R_5.Def
public import DartLean.Slop.RingTheorems.T_544
public import DartLean.Slop.Rings.R_5.P_63
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.ChainConditions.UniformDimensionSimple
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_5_card_eq : Cardinal.mk R_5 = 𝔠 := by
  dsimp [R_5]
  rw [Cardinal.mk_congr (Quaternion.equivProd ℝ)]
  simp [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.continuum_mul_self]

end DartLean
