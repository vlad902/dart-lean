module

public import DartLean.Slop.Rings.R_120.Krull
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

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
