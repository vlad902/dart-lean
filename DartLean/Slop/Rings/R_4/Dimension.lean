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

@[dart_ring_fact]
theorem R_4_krullDim_eq : ringClassicalKrullDim R_4 = 0 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (ringKrullDim_eq_zero_of_field _)

/-- DART's `DIM_000002` (composition length) for `RING_000004`: `1`, because `R_4` is a
division ring (`PROP_000002`). -/
@[dart_ring_fact]
theorem R_4_length_eq : Module.length R_4 R_4 = 1 :=
  length_self_eq_one_of_divisionRing R_4

/-- DART's `DIM_000002` (composition length) for `RING_000004`, **right** value: `1`.
`R_4` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_4_length_op_eq : Module.length R_4ᵐᵒᵖ R_4ᵐᵒᵖ = 1 := by
  rw [length_op_eq_length R_4]; exact R_4_length_eq

/-- DART's `DIM_000006` (uniform dimension) for `RING_00004`: **`1`, on the left**.
`ℂ` is a division ring, so it is simple as a module over itself. -/
@[dart_ring_fact]
theorem R_4_udim_eq : udim R_4 R_4 = 1 := udim_self_eq_one R_4

/-- DART's `DIM_000006` for `RING_00004` **on the right**: also `1` — `R_4ᵐᵒᵖ` is again a
division ring. -/
@[dart_ring_fact]
theorem R_4_udim_op_eq : udim R_4ᵐᵒᵖ R_4ᵐᵒᵖ = 1 := udim_self_eq_one R_4ᵐᵒᵖ

end DartLean
