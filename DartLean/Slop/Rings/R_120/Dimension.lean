module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_120.Properties
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.RingTheorems.T_139
public import DartLean.Slop.RingTheorems.T_141
public import DartLean.Slop.RingTheorems.T_100146
public import DartLean.Slop.Rings.R_120.Krull
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- **`#R_120 = ℵ₀`** (DART `DIM_000003`): countable (`P_149_R_120`) and of characteristic zero (it receives a ring map from `ℚ`). -/
@[dart_ring_fact]
theorem R_120_card_eq : Cardinal.mk R_120 = Cardinal.aleph0 := by
  have : Countable R_120 := P_149_R_120
  exact mk_eq_aleph0_of_ratHom (algebraMap ℚ (MonoidAlgebra ℚ M_120))

/-- DART `DIM_000004` (**left**) for `RING_000120`: **`2`**.  `R_120` is a right fir, hence a
semifir (`T_139`), hence left semihereditary (`T_141`); being countable, it has left
`gl.dim ≤ 2`.  It is not a left fir, so (being a semifir) not left hereditary (`T_100146`), and
left `gl.dim ≥ 2`. -/
@[dart_ring_fact]
theorem R_120_globalDimension_eq : globalDimension.{0} R_120 = 2 := by
  have : Countable R_120 := Cardinal.mk_le_aleph0_iff.mp R_120_card_eq.le
  have h15 : P_15 R_120 := T_139 (Or.inr P_93_right_R_120)
  exact globalDimension_eq_two_of_countable_of_P_71_left (T_141 h15).1
    fun h70 => not_P_93_left_R_120 ((T_100146_left h15).mpr h70)

open R_120.Krull in
/-- **`DIM_000001` for `RING_000120`: infinite classical Krull dimension.**  The kernels of
`ψₘ : ℚ[M] → ℚ[tᵢ : i ∈ ℤ/m] ∗ ℤ` (`y ↦ z`, `xᵢ ↦ t_{-i} z^{-i}`) form a strictly descending chain
`ker ψ₁ ⊋ ker ψ₂ ⊋ ker ψ₄ ⊋ ⋯` of prime ideals (`R_120.Krull.Kr_lt`). -/
@[dart_ring_fact]
theorem R_120_krullDim_eq : ringClassicalKrullDim R_120 = ⊤ := by
  let f : ℕ → {P : TwoSidedIdeal R_120 // IsPrimeIdeal P} := fun k => ⟨Kr (2 ^ k), Kr_isPrime _⟩
  have hf : StrictAnti f := strictAnti_nat_of_succ_lt fun k => by
    change Kr (2 ^ (k + 1)) < Kr (2 ^ k)
    rw [pow_succ, mul_comm]
    exact Kr_lt _ (by positivity)
  rw [ringClassicalKrullDim, Order.krullDim_eq_top_iff]
  exact ⟨fun n => ⟨⟨n, fun i => f (n - i), fun i => hf (by
    have := i.isLt; simp only [Fin.val_castSucc, Fin.val_succ]; omega)⟩, rfl⟩⟩

@[dart_ring_fact]
theorem R_120_krullDim_op_eq : ringClassicalKrullDim R_120ᵐᵒᵖ = ⊤ := by
  rw [ringClassicalKrullDim_op]
  exact R_120_krullDim_eq

end DartLean
