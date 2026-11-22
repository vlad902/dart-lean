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

/-- DART `DIM_000005` for `RING_00088`: **`∞`**, by the same localizations. -/
@[dart_ring_fact]
theorem R_88_weakGlobalDim_eq : weakGlobalDim R_88 = ⊤ :=
  weakGlobalDim_mvPolynomial_nat_eq_top ℝ

end DartLean
