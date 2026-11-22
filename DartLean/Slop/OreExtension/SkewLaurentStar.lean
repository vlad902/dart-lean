module

public import DartLean.Slop.OreExtension.SkewLaurent
public import Mathlib.Algebra.Star.Basic

@[expose] public section

open SkewMonoidAlgebra Multiplicative

namespace DartLean

namespace SkewLaurent

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℤ) k]

/-! # The involution `t ↦ t⁻¹` of a skew Laurent ring

On `k[t, t⁻¹; σ]` (`t a = σ(a) t`), the map fixing `k` and sending `t ↦ t⁻¹` is an
anti-automorphism of order two: `a tⁿ ↦ t⁻ⁿ a = σ⁻ⁿ(a) t⁻ⁿ`.  Indeed
`(a tᵐ)(b tⁿ) = a σᵐ(b) t^{m+n} ↦ σ^{-m-n}(a σᵐ(b)) t^{-m-n}
  = σ⁻ⁿ(b) σ^{-m-n}(a) t^{-m-n} = (σ⁻ⁿ(b) t⁻ⁿ)(σ⁻ᵐ(a) t⁻ᵐ)`
since `k` is commutative.  `SkewLaurent.instStarRing` packages it as a `StarRing`. -/

/-- The involution `a tⁿ ↦ σ⁻ⁿ(a) t⁻ⁿ`. -/
noncomputable def invol (f : SkewLaurent k) : SkewLaurent k :=
  f.coeff.sum fun g a => single g⁻¹ (g⁻¹ • a)

lemma invol_single (g : Multiplicative ℤ) (a : k) :
    invol (single g a : SkewLaurent k) = single g⁻¹ (g⁻¹ • a) := by
  rw [invol, coeff_single, Finsupp.sum_single_index (by rw [smul_zero, single_zero])]

lemma invol_add (f g : SkewLaurent k) : invol (f + g) = invol f + invol g := by
  rw [invol, invol, invol, coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by rw [smul_zero, single_zero])
    (fun _ _ _ => by rw [smul_add, single_add])

lemma invol_zero : invol (0 : SkewLaurent k) = 0 := by
  rw [invol, coeff_zero, Finsupp.sum_zero_index]

lemma invol_invol (f : SkewLaurent k) : invol (invol f) = f := by
  induction f using SkewMonoidAlgebra.induction_on with
  | zero => rw [invol_zero, invol_zero]
  | single g a => rw [invol_single, invol_single, inv_inv, smul_inv_smul]
  | add f g hf hg => rw [invol_add, invol_add, hf, hg]

lemma invol_mul (f g : SkewLaurent k) : invol (f * g) = invol g * invol f := by
  induction f using SkewMonoidAlgebra.induction_on with
  | zero => rw [zero_mul, invol_zero, mul_zero]
  | add f₁ f₂ h₁ h₂ => rw [add_mul, invol_add, h₁, h₂, invol_add, mul_add]
  | single x a =>
    induction g using SkewMonoidAlgebra.induction_on with
    | zero => rw [mul_zero, invol_zero, zero_mul]
    | add g₁ g₂ h₁ h₂ => rw [mul_add, invol_add, h₁, h₂, invol_add, add_mul]
    | single y b =>
      rw [single_mul_single, invol_single, invol_single, invol_single, single_mul_single,
        mul_inv_rev, smul_mul', smul_smul, ← mul_smul, mul_comm (y⁻¹ • b), inv_mul_cancel_right]

/-- **`k[t, t⁻¹; σ]` is a `*`-ring** under `t ↦ t⁻¹` (identity on `k`). -/
@[implicit_reducible]
noncomputable def starRing : StarRing (SkewLaurent k) where
  star := invol
  star_involutive := invol_invol
  star_mul := invol_mul
  star_add := invol_add

end SkewLaurent

end DartLean
