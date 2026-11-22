module

public import DartLean.Slop.Rings.R_64.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open Cardinal PowerSeries

namespace DartLean

/-- Krull dimension `1`: `≤ 1` is `R_64_dimensionLEOne` (lying over the DVR `ℚ⟦x⟧`), and `≥ 1`
because a domain of dimension `≤ 0` is a field, which `ℚ[[x², x³]]` is not. -/
@[dart_ring_fact]
theorem R_64_krullDim_eq : ringClassicalKrullDim R_64 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine eq_of_le_of_not_lt ?_ fun h' ↦ R_64_not_isField ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  · have h'' : ringKrullDim R_64 ≤ 0 := Order.le_of_lt_succ h'
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    exact Ring.KrullDimLE.isField_of_isDomain

@[dart_ring_fact]
theorem R_64_card_eq : Cardinal.mk R_64 = 𝔠 := by
  refine le_antisymm ?_ ?_
  · calc Cardinal.mk R_64 ≤ Cardinal.mk (PowerSeries ℚ) :=
          Cardinal.mk_le_of_injective Subtype.val_injective
    _ = 𝔠 := powerSeries_rat_card
  · rw [← powerSeries_rat_card]
    have hmem : ∀ f : PowerSeries ℚ, (X : PowerSeries ℚ) ^ 2 * f ∈ R_64 := by
      intro f
      rw [mem_R_64, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
      simp [PowerSeries.coeff_X_pow]
    refine Cardinal.mk_le_of_injective (f := fun f : PowerSeries ℚ ↦ (⟨X ^ 2 * f, hmem f⟩ : R_64))
      fun f g h ↦ ?_
    exact mul_left_cancel₀ (pow_ne_zero 2 PowerSeries.X_ne_zero) (congrArg Subtype.val h)

/-- DART's `DIM_000002` (composition length) for `RING_000064`: `∞`.  `R_64` is a
commutative ring of nonzero Krull dimension (`R_64_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_64_length_eq : Module.length R_64 R_64 = ⊤ := by
  have hnt : Nontrivial R_64 := by unfold R_64; infer_instance
  exact length_self_eq_top_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_64_krullDim_eq)]; norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000064`, **right** value: `∞`.
`R_64` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_64_length_op_eq : Module.length R_64ᵐᵒᵖ R_64ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_64]; exact R_64_length_eq

end DartLean
