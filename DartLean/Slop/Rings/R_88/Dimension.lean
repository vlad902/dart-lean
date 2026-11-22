module

public import DartLean.Slop.Rings.R_88.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_88_card_eq : Cardinal.mk R_88 = 𝔠 := by
  dsimp [R_88]
  have e : MvPolynomial ℕ ℝ ≃ ((ℕ →₀ ℕ) →₀ ℝ) := AddMonoidAlgebra.coeffEquiv
  rw [Cardinal.mk_congr e]
  have h1 : Cardinal.mk (ℕ →₀ ℕ) = ℵ₀ := by
    rw [Cardinal.mk_finsupp_of_infinite]; simp
  have : Infinite (ℕ →₀ ℕ) := by rw [Cardinal.infinite_iff, h1]
  rw [Cardinal.mk_finsupp_of_infinite, h1, Cardinal.mk_real]
  simp [Cardinal.aleph0_le_continuum]

/-- DART records the (classical) Krull dimension of `ℝ[x₁,x₂,…]` as `∞`: the chain
`(x₀) ⊊ (x₀,x₁) ⊊ (x₀,x₁,x₂) ⊊ ⋯` of prime ideals has unbounded length, matching the general
`ringKrullDim R + #σ ≤ ringKrullDim (MvPolynomial σ R)` bound specialized to infinite `σ`. -/
@[dart_ring_fact]
theorem R_88_krullDim_eq : ringClassicalKrullDim R_88 = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  dsimp [R_88]
  have h := ringKrullDim_add_enatCard_le_ringKrullDim_mvPolynomial (R := ℝ) ℕ
  simp only [ENat.card_eq_top_of_infinite, WithBot.coe_top] at h
  exact top_le_iff.mp (le_trans (WithBot.le_add_self Order.bot_lt_krullDim.ne' _) h)

/-- DART's `DIM_000002` (composition length) for `RING_000088`: `∞`.  `R_88` is a
commutative ring of nonzero Krull dimension (`R_88_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_88_length_eq : Module.length R_88 R_88 = ⊤ := by
  have hnt : Nontrivial R_88 := by unfold R_88; infer_instance
  exact length_self_eq_top_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_88_krullDim_eq)]; decide)

/-- DART's `DIM_000002` (composition length) for `RING_000088`, **right** value: `∞`.
`R_88` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_88_length_op_eq : Module.length R_88ᵐᵒᵖ R_88ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_88]; exact R_88_length_eq

/-- DART `DIM_000004` (left) for `RING_00088`: **`∞`**.  `ℝ[x₀, x₁, …]` localizes to
`K[x₁, …, xₙ]` (`K` a field) for every `n`, which has global dimension `n` (Hilbert's syzygy
theorem), and global dimension does not grow under localization. -/
@[dart_ring_fact]
theorem R_88_globalDimension_eq : globalDimension.{0} R_88 = ⊤ :=
  globalDimension_mvPolynomial_nat_eq_top ℝ

/-- DART `DIM_000005` for `RING_00088`: **`∞`**, by the same localizations. -/
@[dart_ring_fact]
theorem R_88_weakGlobalDim_eq : weakGlobalDim R_88 = ⊤ :=
  weakGlobalDim_mvPolynomial_nat_eq_top ℝ

end DartLean
