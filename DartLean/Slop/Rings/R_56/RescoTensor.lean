module

public import DartLean.Slop.Rings.R_56.RescoVDomain
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

/-! # Resco's Theorem for `T = D ⊗_k k(x)` (right modules)

R. Resco, *Division rings and V-domains*, Proc. Amer. Math. Soc. **99** (1987) 427–431,
**Theorem**, (ii) ⟹ (i): if `D` has the conjugacy property and `T = D ⊗_k k(x)` is not a
division ring, then every simple right `T`-module is injective and any two simple right
`T`-modules are isomorphic — i.e. `T` is a right V-domain with a unique simple right module.

This instantiates the abstract `RescoData.baer_and_unique` (`DartLean/Slop/Rings/R_56/RescoVDomain.lean`)
with `A = Tᵐᵒᵖ` (right `T`-modules are left `Tᵐᵒᵖ`-modules), `E = Dᵐᵒᵖ` acting through
`D ⊗ 1`, and `x = 1 ⊗ x`.  The conjugacy property of `D` (for matrices) becomes the one for
endomorphisms of `(Dᵐᵒᵖ)ⁿ` via `HasConjugacyProperty.hasEndConjugacy_op`.
-/

namespace DartLean

open Polynomial TensorProduct MulOpposite

namespace R_56.RescoTensor

variable {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]

local notation "T" => D ⊗[k] RatFunc k

/-- `1 ⊗ r` is central in `D ⊗ k(x)`. -/
theorem one_tmul_mul_comm (r : RatFunc k) (z : T) :
    ((1 : D) ⊗ₜ r) * z = z * ((1 : D) ⊗ₜ r) := by
  induction z using TensorProduct.inductionOn with
  | tmul d p => simp [mul_comm]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]

/-- `x = 1 ⊗ X`, read in `Tᵐᵒᵖ`. -/
noncomputable def xOp : (T)ᵐᵒᵖ := op ((1 : D) ⊗ₜ RatFunc.X)

theorem xOp_comm (a : (T)ᵐᵒᵖ) : (xOp : (T)ᵐᵒᵖ) * a = a * xOp := by
  apply unop_injective
  simp only [xOp, unop_mul, unop_op]
  exact (one_tmul_mul_comm _ _).symm

theorem ιE_eq (e : Dᵐᵒᵖ) : ιE (T)ᵐᵒᵖ e = op (unop e ⊗ₜ (1 : RatFunc k)) := by
  rw [ιE_apply]
  apply unop_injective
  rw [unop_smul, unop_one, unop_op, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul',
    MulOpposite.smul_eq_mul_unop, one_mul]

theorem op_one_tmul_central (r : RatFunc k) (a : (T)ᵐᵒᵖ) :
    op ((1 : D) ⊗ₜ r) * a = a * op ((1 : D) ⊗ₜ r) := by
  apply unop_injective
  simp only [unop_mul, unop_op]
  exact (one_tmul_mul_comm _ _).symm

theorem ιE_algebraMap (c : k) :
    ιE (T)ᵐᵒᵖ (algebraMap k Dᵐᵒᵖ c) = op ((1 : D) ⊗ₜ algebraMap k (RatFunc k) c) := by
  rw [ιE_eq, MulOpposite.algebraMap_apply, unop_op, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem px_map (p : k[X]) :
    px (xOp : (T)ᵐᵒᵖ) xOp_comm (p.map (algebraMap k Dᵐᵒᵖ)) =
      op ((1 : D) ⊗ₜ algebraMap k[X] (RatFunc k) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, hp, hq, tmul_add]
  | monomial n c =>
    rw [Polynomial.map_monomial, px_monomial, ιE_algebraMap]
    apply unop_injective
    simp only [xOp, unop_mul, unop_pow, unop_op]
    rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      ← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, mul_comm]

/-- The `RescoData` for `A = Tᵐᵒᵖ`, `E = Dᵐᵒᵖ`, `x = 1 ⊗ x`. -/
theorem rescoData : RescoData k Dᵐᵒᵖ (xOp : (T)ᵐᵒᵖ) where
  comm := xOp_comm
  central c a := by rw [ιE_algebraMap]; exact op_one_tmul_central _ a
  isUnit q hq := by
    rw [px_map]
    have hq' : algebraMap k[X] (RatFunc k) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
    refine ⟨⟨op ((1 : D) ⊗ₜ algebraMap k[X] (RatFunc k) q),
      op ((1 : D) ⊗ₜ (algebraMap k[X] (RatFunc k) q)⁻¹), ?_, ?_⟩, rfl⟩ <;>
      apply unop_injective <;>
      simp [hq', Algebra.TensorProduct.one_def]
  gen a := by
    obtain ⟨s, rfl⟩ := op_surjective a
    induction s using TensorProduct.inductionOn with
    | tmul d r =>
      refine ⟨r.denom, RatFunc.denom_ne_zero r,
        r.num.map (algebraMap k Dᵐᵒᵖ) * Polynomial.C (op d), ?_⟩
      have hr : algebraMap k[X] (RatFunc k) r.denom * r = algebraMap k[X] (RatFunc k) r.num := by
        have h := RatFunc.num_div_denom r
        rw [div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))] at h
        rw [h, mul_comm]
      rw [map_mul, px_map, px_map, px_C, ιE_eq, unop_op]
      apply unop_injective
      simp [hr]
    | add s t hs ht =>
      obtain ⟨q₁, hq₁, p₁, h₁⟩ := hs
      obtain ⟨q₂, hq₂, p₂, h₂⟩ := ht
      refine ⟨q₁ * q₂, mul_ne_zero hq₁ hq₂,
        p₁ * q₂.map (algebraMap k Dᵐᵒᵖ) + p₂ * q₁.map (algebraMap k Dᵐᵒᵖ), ?_⟩
      have hc : px (xOp : (T)ᵐᵒᵖ) xOp_comm (q₂.map (algebraMap k Dᵐᵒᵖ)) *
          px (xOp : (T)ᵐᵒᵖ) xOp_comm (q₁.map (algebraMap k Dᵐᵒᵖ)) =
          px (xOp : (T)ᵐᵒᵖ) xOp_comm (q₁.map (algebraMap k Dᵐᵒᵖ)) *
          px (xOp : (T)ᵐᵒᵖ) xOp_comm (q₂.map (algebraMap k Dᵐᵒᵖ)) := by
        rw [px_map, px_map]; exact op_one_tmul_central _ _
      rw [map_add, map_mul, map_mul, ← h₁, ← h₂, Polynomial.map_mul, map_mul, op_add, add_mul,
        mul_assoc (op t), hc, mul_assoc]

/-- **Resco's Theorem, (ii) ⟹ (i)** (Resco 1987, Theorem): if `D` has the conjugacy property
over `k` and `T = D ⊗_k k(x)` is not a division ring (`T_T` is not simple), then every simple
right `T`-module is injective (Baer) and any two simple right `T`-modules are isomorphic. -/
theorem baer_and_unique (hD : HasConjugacyProperty k D) (hT : ¬ IsSimpleModule (T)ᵐᵒᵖ (T)ᵐᵒᵖ) :
    (∀ (M : Type*) [AddCommGroup M] [Module (T)ᵐᵒᵖ M],
        IsSimpleModule (T)ᵐᵒᵖ M → Module.Baer (T)ᵐᵒᵖ M) ∧
      ∀ (M N : Type*) [AddCommGroup M] [Module (T)ᵐᵒᵖ M] [AddCommGroup N] [Module (T)ᵐᵒᵖ N],
        IsSimpleModule (T)ᵐᵒᵖ M → IsSimpleModule (T)ᵐᵒᵖ N → Nonempty (M ≃ₗ[(T)ᵐᵒᵖ] N) :=
  rescoData.baer_and_unique hD.hasEndConjugacy_op hT

end R_56.RescoTensor

end DartLean
