module

public import DartLean.Slop.Rings.R_85.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.ChainConditions.UniformDimensionSimple
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

open Cardinal

namespace DartLean

/-- `ℚ_[2]` has cardinality the continuum: as a quotient of Cauchy sequences valued in `ℚ` it has
size at most `𝔠`, and as a complete nontrivially normed field it has size at least `𝔠`. -/
@[dart_ring_fact]
theorem R_85_card_eq : Cardinal.mk R_85 = Cardinal.continuum := by
  dsimp [R_85]
  apply le_antisymm
  · calc Cardinal.mk (Padic 2) ≤ Cardinal.mk (PadicSeq 2) := Cardinal.mk_quotient_le
      _ ≤ Cardinal.mk (ℕ → ℚ) := Cardinal.mk_subtype_le _
      _ = Cardinal.continuum := by
          rw [Cardinal.mk_arrow]
          simp [Cardinal.aleph0_power_aleph0]
  · exact continuum_le_cardinal_of_nontriviallyNormedField (Padic 2)

@[dart_ring_fact]
theorem R_85_krullDim_eq : ringClassicalKrullDim R_85 = 0 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  dsimp [R_85]
  exact ringKrullDim_eq_zero_of_field (Padic 2)

/-- DART's `DIM_000002` (composition length) for `RING_000085`: `1`, because `R_85` is a
division ring (`PROP_000002`). -/
@[dart_ring_fact]
theorem R_85_length_eq : Module.length R_85 R_85 = 1 :=
  length_self_eq_one_of_divisionRing R_85

/-- DART's `DIM_000002` (composition length) for `RING_000085`, **right** value: `1`.
`R_85` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_85_length_op_eq : Module.length R_85ᵐᵒᵖ R_85ᵐᵒᵖ = 1 := by
  rw [length_op_eq_length R_85]; exact R_85_length_eq

/-- DART's `DIM_000006` (uniform dimension) for `RING_000085`: **`1`, on the left**.
The field `ℚ₂` of 2-adic numbers is a division ring, so it is simple as a module over itself. -/
@[dart_ring_fact]
theorem R_85_udim_eq : udim R_85 R_85 = 1 := udim_self_eq_one R_85

/-- DART's `DIM_000006` for `RING_000085` **on the right**: also `1` — `R_85ᵐᵒᵖ` is again a
division ring. -/
@[dart_ring_fact]
theorem R_85_udim_op_eq : udim R_85ᵐᵒᵖ R_85ᵐᵒᵖ = 1 := udim_self_eq_one R_85ᵐᵒᵖ

end DartLean
