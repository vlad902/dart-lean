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

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000005 = ℍ`, Hamilton's
quaternions: **`0`** on both sides (DART records the cell as raw input, no `Logic` reason).

`ℍ` is a division ring, hence Artinian on both sides (`P_63_left_R_5`), so `T_544` applies.
Mathlib's `ringKrullDim` needs a `CommSemiring` and `ℍ` is not commutative, so — following the
convention of the other noncommutative `Krull.lean` files in this repo — the statement uses
`ringClassicalKrullDim`, the `Order.krullDim` of the poset of prime **two-sided** ideals, which
`ringClassicalKrullDim_eq_ringKrullDim` shows agrees with `ringKrullDim` on commutative rings.
That is exactly DART's "supremum of lengths of chains of prime ideals". -/
@[dart_ring_fact]
theorem R_5_krullDim_eq : ringClassicalKrullDim R_5 = 0 :=
  T_544 (Or.inl P_63_left_R_5)

/-- The same on the right; `ringClassicalKrullDim` is left/right symmetric
(`ringClassicalKrullDim_op`). -/
@[dart_ring_fact]
theorem R_5_krullDim_op_eq : ringClassicalKrullDim R_5ᵐᵒᵖ = 0 := by
  rw [ringClassicalKrullDim_op]; exact R_5_krullDim_eq

/-- DART's `DIM_000002` (composition length) for `RING_000005`: `1`, because `R_5` is a
division ring (`PROP_000002`). -/
@[dart_ring_fact]
theorem R_5_length_eq : Module.length R_5 R_5 = 1 :=
  length_self_eq_one_of_divisionRing R_5

/-- DART's `DIM_000002` (composition length) for `RING_000005`, **right** value: `1`.
The opposite of a division ring is a division ring. -/
@[dart_ring_fact]
theorem R_5_length_op_eq : Module.length R_5ᵐᵒᵖ R_5ᵐᵒᵖ = 1 :=
  length_self_eq_one_of_divisionRing R_5ᵐᵒᵖ

/-- DART's `DIM_000006` (uniform dimension) for `RING_00005`: **`1`, on the left**.
Hamilton's quaternions `ℍ` is a division ring, so it is simple as a module over itself. -/
@[dart_ring_fact]
theorem R_5_udim_eq : udim R_5 R_5 = 1 := udim_self_eq_one R_5

/-- DART's `DIM_000006` for `RING_00005` **on the right**: also `1` — `R_5ᵐᵒᵖ` is again a
division ring. -/
@[dart_ring_fact]
theorem R_5_udim_op_eq : udim R_5ᵐᵒᵖ R_5ᵐᵒᵖ = 1 := udim_self_eq_one R_5ᵐᵒᵖ

end DartLean
