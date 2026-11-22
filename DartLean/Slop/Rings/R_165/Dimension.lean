module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_165.Properties
public import DartLean.Slop.Rings.R_165.Krull
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- **`#R_165 = ℵ₀`** (DART `DIM_000003`): countable (`P_149_R_165`) and of characteristic zero (it receives a ring map from `ℚ`). -/
@[dart_ring_fact]
theorem R_165_card_eq : Cardinal.mk R_165 = Cardinal.aleph0 := by
  have : Countable R_165 := P_149_R_165
  exact mk_eq_aleph0_of_ratHom (algebraMap ℚ (FreeAlgebra ℚ (Fin 2)))

open R_165 in
/-- **`DIM_000001` for `RING_000165`: `ℚ⟨x, y⟩` has infinite classical Krull dimension**, via the
strictly descending chain of completely prime ideals `K₁ ⊋ K₂ ⊋ K₄ ⊋ ⋯`. -/
@[dart_ring_fact]
theorem R_165_krullDim_eq : ringClassicalKrullDim R_165 = ⊤ := by
  change ringClassicalKrullDim (FreeAlgebra ℚ (Fin 2)) = ⊤
  let f : ℕ → {P : TwoSidedIdeal (FreeAlgebra ℚ (Fin 2)) // IsPrimeIdeal P} := fun k => ⟨K (2 ^ k), K_isPrime _⟩
  have hf : StrictAnti f := strictAnti_nat_of_succ_lt fun k => by
    change K (2 ^ (k + 1)) < K (2 ^ k)
    rw [pow_succ, mul_comm]
    exact K_lt _ (by positivity)
  rw [ringClassicalKrullDim, Order.krullDim_eq_top_iff]
  exact ⟨fun n => ⟨⟨n, fun i => f (n - i), fun i => hf (by
    have := i.isLt; simp only [Fin.val_castSucc, Fin.val_succ]; omega)⟩, rfl⟩⟩

@[dart_ring_fact]
theorem R_165_krullDim_op_eq : ringClassicalKrullDim R_165ᵐᵒᵖ = ⊤ := by
  rw [ringClassicalKrullDim_op]
  exact R_165_krullDim_eq

end DartLean
