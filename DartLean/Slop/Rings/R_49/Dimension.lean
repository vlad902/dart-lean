module

public import DartLean.Slop.Rings.R_49.Def
public import DartLean.Slop.ChainConditions.CompositionLengthTriangular
public import DartLean.Slop.Rings.R_49.Subsets
public import DartLean.Slop.Socle.LoewyLocal
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_49_card_eq : Cardinal.mk R_49 = 𝔠 := by
  have : Cardinal.mk R_49 = Cardinal.mk (ℝ × ℝ) := rfl
  rw [this, Cardinal.mk_prod, Cardinal.mk_real]
  simp [Cardinal.continuum_mul_self]

@[dart_ring_fact]
theorem R_49_krullDim_eq : ringClassicalKrullDim R_49 = 0 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance)

/-! # `DIM_000002` (composition length) for `RING_000049`: `2` on both sides

`R_49 = ℝ[x]/(x²)` is the ring of dual numbers `DualNumber ℝ = TrivSqZeroExt ℝ ℝ`, i.e. the
split square-zero extension of `ℝ` by the one-dimensional `ℝ`-bimodule `ℝ`.  So
`length_trivSqZeroExt` gives

  `ℓ(R_49) = ℓ_ℝ(ℝ) + ℓ(ℝ) = 1 + 1 = 2`,

the composition series being `0 ⊂ (x) ⊂ R_49`.  The ring is commutative, so `length_op_eq_length`
transports the value to DART's right-hand cell.
-/

/-- DART's `DIM_000002` (composition length) for `RING_000049`, **left** value: `2`. -/
@[dart_ring_fact]
theorem R_49_length_eq : Module.length R_49 R_49 = 2 := by
  change Module.length (TrivSqZeroExt ℝ ℝ) (TrivSqZeroExt ℝ ℝ) = 2
  rw [length_trivSqZeroExt ℝ ℝ, length_self_eq_one_of_divisionRing ℝ]
  rfl

/-- DART's `DIM_000002` (composition length) for `RING_000049`, **right** value: `2`. -/
@[dart_ring_fact]
theorem R_49_length_op_eq : Module.length R_49ᵐᵒᵖ R_49ᵐᵒᵖ = 2 := by
  rw [length_op_eq_length R_49, R_49_length_eq]

local instance : IsLocalRing R_49 := inferInstanceAs (IsLocalRing (TrivSqZeroExt ℝ ℝ))

/-- **DART's `DIM_000007` for `RING_000049`**: Loewy length `2`. `R_49 = ℝ[ε]` is local with
radical `{x | fst x = 0} = (ε)`, `J² = 0` and `J ≠ 0`. -/
@[dart_ring_fact]
theorem R_49_loewyLength_eq : loewyLengthLeft R_49 = 2 := by
  have hJ : ∀ x : R_49, x ∈ Ring.jacobson R_49 ↔ TrivSqZeroExt.fst x = 0 := fun x => by
    have := (congrArg (x ∈ ·) R_49_jacobson_eq).to_iff
    exact this
  refine loewyLengthLeft_eq_two_of_isLocalRing ?_ ?_
  · rw [jacobson_sq_eq_mul, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [hJ] at ha hb
    rw [Ideal.mem_bot]
    have ha' : a = TrivSqZeroExt.inr a.snd := by
      rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq a, ha]; simp
    have hb' : b = TrivSqZeroExt.inr b.snd := by
      rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq b, hb]; simp
    rw [ha', hb']
    exact TrivSqZeroExt.inr_mul_inr _ _ _
  · intro h
    have : (TrivSqZeroExt.inr 1 : R_49) ∈ Ring.jacobson R_49 := by rw [hJ]; simp
    rw [h, Ideal.mem_bot] at this
    have := congrArg TrivSqZeroExt.snd this
    simp at this

end DartLean
