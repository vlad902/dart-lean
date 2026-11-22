module

public import DartLean.Slop.Rings.R_3.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.ChainConditions.UniformDimensionSimple
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_3_card_eq : Cardinal.mk R_3 = 𝔠 := by
  dsimp [R_3]
  exact Cardinal.mk_real

end DartLean
