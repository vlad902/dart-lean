module

public import DartLean.Slop.Rings.R_8.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import Mathlib.RingTheory.KrullDimension.Field
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- **DART's recorded cardinality `p` for `RING_000008`.** -/
@[dart_ring_fact]
theorem R_8_card_eq (prm : R_8.Param) : Cardinal.mk (R_8 prm) = prm.p := by
  rw [show (R_8 prm : Type) = ZMod prm.p from rfl, Cardinal.mk_fintype, ZMod.card]

end DartLean
