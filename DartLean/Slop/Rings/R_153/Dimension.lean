module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_153.Def
public import DartLean.Slop.Rings.R_153.Krull
public import DartLean.Slop.Rings.R_153.GlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.ChainDomainCountableIdeal
public import DartLean.Slop.Dimension.ClassicalKrullChain
public import Mathlib.Analysis.Complex.Cardinality
public import DartLean.Slop.Rings.R_153.Anti

@[expose] public section

namespace DartLean

/-- **`#R_153 = 𝔠`** (DART `DIM_000003`): `R_153` sits in `ℚ(i)[[x; σ]] ≅ (ℕ → ℚ(i))` as a set,
and contains every series with constant term `0`. -/
@[dart_ring_fact]
theorem R_153_card_eq : Cardinal.mk R_153 = Cardinal.continuum := by
  have hG : Cardinal.mk GaussRat ≤ Cardinal.continuum := by
    calc Cardinal.mk GaussRat ≤ Cardinal.mk ℂ :=
          Cardinal.mk_le_of_injective Subtype.val_injective
      _ = Cardinal.continuum := Cardinal.mk_complex
  have hN : Cardinal.mk (ℕ → GaussRat) = Cardinal.continuum := mk_arrow_eq_continuum hG
  refine le_antisymm ?_ ?_
  · rw [← hN]
    refine Cardinal.mk_le_of_injective
      (f := fun f : R_153 => (Subtype.val (show ↥R_153Sub from f)).coeff) ?_
    intro a b hab
    exact Subtype.ext (SkewPowerSeries.coeff_injective hab)
  · rw [← hN]
    let g : (ℕ → GaussRat) → R_153 := fun a =>
      ⟨SkewPowerSeries.ofCoeff fun n => Nat.casesOn n 0 a, by simp⟩
    refine Cardinal.mk_le_of_injective (f := g) fun a b hab => ?_
    funext n
    have := congrArg (fun f : R_153 => (Subtype.val (show ↥R_153Sub from f)).coeff (n + 1)) hab
    simpa [g] using this

open R_153.Krull in
/-- **`DIM_000001` for `RING_000153`: classical Krull dimension `2`** (DaRT's own
`krull_dim: 2`).  The prime ideals are exactly `0 ⊊ P₁ ⊊ P₂`. -/
@[dart_ring_fact]
theorem R_153_krullDim_eq : ringClassicalKrullDim R_153 = 2 := by
  change ringClassicalKrullDim ↥R_153Sub = ((2 : ℕ) : WithBot ℕ∞)
  refine ringClassicalKrullDim_eq_of_primes_chain ![⊥, P1, P2] ?_ ?_ ?_
  · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i
    · exact bot_lt_P1
    · exact P1_lt_P2
  · intro k
    fin_cases k
    · exact bot_isPrime
    · exact P1_isPrime
    · exact P2_isPrime
  · intro P hP
    by_cases h : ∃ f ∈ P, c0 f ≠ 0
    · obtain ⟨f, hf, hf0⟩ := h
      exact ⟨2, eq_P2 hP hf hf0⟩
    · push Not at h
      by_cases hb : P = ⊥
      · exact ⟨0, hb⟩
      · exact ⟨1, eq_P1 hP (fun f hf => mem_P1.mpr (h f hf)) hb⟩

@[dart_ring_fact]
theorem R_153_krullDim_op_eq : ringClassicalKrullDim R_153ᵐᵒᵖ = 2 := by
  rw [ringClassicalKrullDim_op]
  exact R_153_krullDim_eq

open R_153 in
/-- **`DIM_000004` (left) for `RING_000153`: global dimension `2`.** -/
@[dart_ring_fact]
theorem R_153_globalDimension_eq : globalDimension.{0} R_153 = 2 :=
  globalDimension_eq_two (R := ↥R_153Sub)
    (ChainCountable.globalDimension_le_two_of_chain R_153.left_comparable exists_gen)
    not_projective_K0

/-- **`DIM_000004` (right) for `RING_000153`: global dimension `2`** (anti-automorphism). -/
@[dart_ring_fact]
theorem R_153_globalDimension_op_eq : globalDimension.{0} R_153ᵐᵒᵖ = 2 := by
  rw [← globalDimension_eq_of_ringEquiv R_153.opRingEquiv]
  exact R_153_globalDimension_eq

end DartLean
