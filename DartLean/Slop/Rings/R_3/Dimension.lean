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

@[dart_ring_fact]
theorem R_3_krullDim_eq : ringClassicalKrullDim R_3 = 0 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (ringKrullDim_eq_zero_of_field _)

/-- DART's `DIM_000002` (composition length) for `RING_000003`: `1`, because `R_3` is a
division ring (`PROP_000002`). -/
@[dart_ring_fact]
theorem R_3_length_eq : Module.length R_3 R_3 = 1 :=
  length_self_eq_one_of_divisionRing R_3

/-- DART's `DIM_000002` (composition length) for `RING_000003`, **right** value: `1`.
`R_3` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_3_length_op_eq : Module.length R_3ᵐᵒᵖ R_3ᵐᵒᵖ = 1 := by
  rw [length_op_eq_length R_3]; exact R_3_length_eq

/-- DART's `DIM_000006` (uniform dimension) for `RING_00003`: **`1`, on the left**.
`ℝ` is a division ring, so it is simple as a module over itself. -/
@[dart_ring_fact]
theorem R_3_udim_eq : udim R_3 R_3 = 1 := udim_self_eq_one R_3

/-- DART's `DIM_000006` for `RING_00003` **on the right**: also `1` — `R_3ᵐᵒᵖ` is again a
division ring. -/
@[dart_ring_fact]
theorem R_3_udim_op_eq : udim R_3ᵐᵒᵖ R_3ᵐᵒᵖ = 1 := udim_self_eq_one R_3ᵐᵒᵖ

end DartLean
