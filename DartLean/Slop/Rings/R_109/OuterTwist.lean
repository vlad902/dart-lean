module

public import DartLean.Slop.OreExtension.SkewLaurentSimple
public import DartLean.Slop.Rings.R_109.Def

@[expose] public section

open Polynomial

namespace DartLean

/-! # The Frobenius of `𝔽̄₂` is an outer twist

Cozzens' ring is `L = 𝔽̄₂[t, t⁻¹; ρ]` with `ρ` the Frobenius `a ↦ a²`.  A skew Laurent ring over a
field is simple as soon as no positive power of the twist is the identity
(`SkewLaurent.isSimpleRing_of_outerTwist`), and for the Frobenius that is immediate: `ρⁿ` fixes `a`
iff `a^(2ⁿ) = a`, and the polynomial `X^(2ⁿ) − X` has at most `2ⁿ` roots while `𝔽̄₂` — being
algebraically closed — is infinite. -/

/-- **The Frobenius of `𝔽̄₂` has infinite order.** -/
theorem outerTwist_cozzens : SkewLaurent.OuterTwist CozzensField.{u} := by
  intro n hn
  set P : Polynomial CozzensField.{u} := X ^ (2 ^ n) - X with hP
  have h2 : (1 : ℕ) ≠ 2 ^ n := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hcoeff : P.coeff (2 ^ n) = 1 := by
    rw [hP, coeff_sub, coeff_X_pow, ite_eq_left rfl, coeff_X, ite_eq_right (Ne.symm h2), sub_zero]
  have hPne : P ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  obtain ⟨a, ha⟩ := (Polynomial.finite_setOfPred_isRoot hPne).infinite_compl.nonempty
  refine ⟨a, ?_⟩
  rw [R_109.sg_natCast]
  intro hz
  refine ha ?_
  change P.IsRoot a
  simp only [hP, IsRoot.def, eval_sub, eval_pow, eval_X, hz, sub_self]

end DartLean
