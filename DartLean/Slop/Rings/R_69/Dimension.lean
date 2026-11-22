module

public import DartLean.Slop.Rings.R_69.Def
public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

open KrullPoly

@[dart_ring_fact]
theorem R_69_card_eq : Cardinal.mk R_69 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 R_69

/-- `ringKrullDim R_69 = 1`, DART's recorded classical Krull dimension for `RING_000069`: a
discrete valuation ring is a local PID that is not a field. -/
@[dart_ring_fact]
theorem R_69_krullDim_eq : ringClassicalKrullDim R_69 = 1 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField _))

/-! # `DIM_000005` (weak global dimension) for `RING_000069`

`R_69` is a principal ideal domain that is not a field, so every ideal is projective
(`projective_ideal_of_isPrincipalIdealRing`) and it is not semisimple; hence its weak global
dimension is `1`.
-/

end DartLean
