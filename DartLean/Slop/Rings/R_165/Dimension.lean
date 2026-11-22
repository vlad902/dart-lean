module

public import DartLean.Slop.Rings.R_165.Krull
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_165.Def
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
