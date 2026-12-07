module

public import Mathlib.Algebra.Group.Units.Opposite

public import Mathlib.LinearAlgebra.TensorProduct.Opposite
public import DartLean.Slop.Rings.R_56.RescoVDomain
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

/-! # The conjugacy property passes to the opposite skew field

If `D` has the conjugacy property over `k` (Resco Definition 2), so does `Dᵐᵒᵖ`: the transpose
`AlgEquiv.mopMatrix : Mₙ(Dᵐᵒᵖ) ≃ₐ[k] Mₙ(D)ᵐᵒᵖ` preserves total transcendence and turns
`γ α = β γ` into `αᵀ γᵀ = γᵀ βᵀ`.  Together with `(Dᵐᵒᵖ ⊗_k k(x))ᵐᵒᵖ ≃ D ⊗_k k(x)` (`opTensorEquiv`),
this lets Resco's Theorem (`R_56.RescoTensor.baer_and_unique`, about *right* `D ⊗ k(x)`-modules) speak
about *left* `D ⊗ k(x)`-modules.
-/

namespace DartLean

open Polynomial MulOpposite TensorProduct

theorem aeval_op_eq {k B : Type*} [Field k] [Ring B] [Algebra k B] (b : B) (q : k[X]) :
    aeval (op b) q = op (aeval b q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, op_add]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, op_mul, op_pow]
    exact Algebra.commutes c _

theorem IsTotallyTranscendental.unop {k B : Type*} [Field k] [Ring B] [Algebra k B] {b : Bᵐᵒᵖ}
    (h : IsTotallyTranscendental k b) : IsTotallyTranscendental k b.unop := by
  intro q hq
  have := h q hq
  rw [← op_unop b, aeval_op_eq] at this
  exact isUnit_op.mp this

/-- The conjugacy property passes from `D` to `Dᵐᵒᵖ`. -/
theorem HasConjugacyProperty.op {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]
    (h : HasConjugacyProperty k D) : HasConjugacyProperty k Dᵐᵒᵖ := by
  intro n α β hα hβ
  set σ : Matrix (Fin n) (Fin n) Dᵐᵒᵖ ≃ₐ[k] (Matrix (Fin n) (Fin n) D)ᵐᵒᵖ :=
    AlgEquiv.mopMatrix
  obtain ⟨γ', hγ', hrel⟩ := h n (σ β).unop (σ α).unop (IsTotallyTranscendental.map k σ hβ).unop
    (IsTotallyTranscendental.map k σ hα).unop
  refine ⟨σ.symm (MulOpposite.op γ'), hγ'.op.map σ.symm, ?_⟩
  apply σ.injective
  apply unop_injective
  rw [map_mul, map_mul, σ.apply_symm_apply, unop_mul, unop_mul, unop_op]
  exact hrel.symm

/-- `(Dᵐᵒᵖ ⊗_k k(x))ᵐᵒᵖ ≃ D ⊗_k k(x)`. -/
noncomputable def opTensorEquiv (k D : Type*) [Field k] [DivisionRing D] [Algebra k D] :
    (Dᵐᵒᵖ ⊗[k] RatFunc k)ᵐᵒᵖ ≃+* D ⊗[k] RatFunc k :=
  ((Algebra.TensorProduct.opAlgEquiv k k Dᵐᵒᵖ (RatFunc k)).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.opOp k D).symm
      (AlgEquiv.toOpposite k (RatFunc k)).symm)).toRingEquiv

end DartLean
