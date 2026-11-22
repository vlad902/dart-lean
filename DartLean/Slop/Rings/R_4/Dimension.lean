module

public import DartLean.Slop.Rings.R_4.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.ChainConditions.UniformDimensionSimple
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_4_card_eq : Cardinal.mk R_4 = 𝔠 := by
  dsimp [R_4]
  exact Cardinal.mk_complex

end DartLean
