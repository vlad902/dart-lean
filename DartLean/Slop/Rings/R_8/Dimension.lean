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

/-- DART's `DIM_000001` (Krull dimension) for `RING_000008`: `0`, `R_8` being a field. -/
@[dart_ring_fact]
theorem R_8_krullDim_eq (prm : R_8.Param) : ringClassicalKrullDim (R_8 prm) = 0 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (ringKrullDim_eq_zero_of_field (R_8 prm))

/-- DART's `DIM_000002` (composition length) for `RING_000008`: `1`, `R_8` being a division
ring (`P_2`). -/
@[dart_ring_fact]
theorem R_8_length_eq (prm : R_8.Param) : Module.length (R_8 prm) (R_8 prm) = 1 :=
  length_self_eq_one_of_divisionRing (R_8 prm)

/-- DART's `DIM_000002` for `RING_000008`, **right** value: `1`. `R_8` is commutative, so
DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_8_length_op_eq (prm : R_8.Param) : Module.length (R_8 prm)ᵐᵒᵖ (R_8 prm)ᵐᵒᵖ = 1 := by
  rw [length_op_eq_length (R_8 prm)]; exact R_8_length_eq prm

end DartLean
