module

public import DartLean.Slop.Rings.R_18.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.ChainConditions.UniformDimensionSimple
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Data.Rat.Encodable
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_18_card_eq : Cardinal.mk R_18 = ℵ₀ := by
  dsimp [R_18]
  have h : ∀ x : AlgebraicClosure ℚ, IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic
  rw [← Cardinal.mk_congr (Equiv.subtypeUnivEquiv h)]
  exact Algebraic.cardinalMk_of_countable_of_charZero ℚ (AlgebraicClosure ℚ)

@[dart_ring_fact]
theorem R_18_krullDim_eq : ringClassicalKrullDim R_18 = 0 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  dsimp [R_18]
  exact ringKrullDim_eq_zero_of_field (AlgebraicClosure ℚ)

/-- DART's `DIM_000002` (composition length) for `RING_000018`: `1`, because `R_18` is a
division ring (`PROP_000002`). -/
@[dart_ring_fact]
theorem R_18_length_eq : Module.length R_18 R_18 = 1 :=
  length_self_eq_one_of_divisionRing R_18

/-- DART's `DIM_000002` (composition length) for `RING_000018`, **right** value: `1`.
`R_18` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_18_length_op_eq : Module.length R_18ᵐᵒᵖ R_18ᵐᵒᵖ = 1 := by
  rw [length_op_eq_length R_18]; exact R_18_length_eq

/-- DART's `DIM_000006` (uniform dimension) for `RING_000018`: **`1`, on the left**.
The field of algebraic numbers is a division ring, so it is simple as a module over itself. -/
@[dart_ring_fact]
theorem R_18_udim_eq : udim R_18 R_18 = 1 := udim_self_eq_one R_18

/-- DART's `DIM_000006` for `RING_000018` **on the right**: also `1` — `R_18ᵐᵒᵖ` is again a
division ring. -/
@[dart_ring_fact]
theorem R_18_udim_op_eq : udim R_18ᵐᵒᵖ R_18ᵐᵒᵖ = 1 := udim_self_eq_one R_18ᵐᵒᵖ

end DartLean
