module

public import DartLean.Slop.OreExtension.OrePolynomial
public import DartLean.Slop.TauCetiBridge.SkewPolynomialTwist
public import DartLean.Slop.OreExtension.SkewPolynomialNotRightPrincipal

@[expose] public section

universe u v

namespace DartLean

/-! # The universal property of `k[t; σ, δ]`, and the inner case `k[t; σ, δ] ≅ k[s; σ]`

Two things are supplied here.

* `OrePoly.lift`: a ring `S`, a ring hom `f : k →+* S` and an element `s : S` obeying the defining
  relation `s · f a = f (σ a) · s + f (δ a)` determine a ring hom `k[t; σ, δ] →+* S` sending `t`
  to `s`; together with `OrePoly.ringHom_ext` (two ring homs out of `k[t; σ, δ]` agreeing on the
  constants and on `t` are equal) this is the universal property of the Ore extension.

* `OrePoly.equivSkewOfInner`: when `δ` is the **inner** `σ`-derivation `δ(a) = σ(a)c - ca`
  attached to some `c ∈ k`, the change of variable `s = t + c` — which obeys `s·a = σ(a)·s` on the
  nose — is a ring isomorphism `k[t; σ, δ] ≅ k[s; σ]` onto Mathlib's `SkewPolynomial k`.  So an
  Ore extension by an inner derivation carries no more information than the derivation-free one,
  and all of the `SkewPolynomial` theory (degree, domain, left division) transports to it. -/

namespace OrePoly

variable {k : Type u} [Ring k] {σ : k →+* k} (δ : OreDerivation k σ)

/-! ### Monomial calculus -/

/-- `k[t; σ, δ]` is the free left `k`-module on the powers of `t`, so an additive statement may be
checked on the monomials. -/
theorem induction_linear {motive : OrePoly δ → Prop} (p : OrePoly δ) (zero : motive 0)
    (add : ∀ p q : OrePoly δ, motive p → motive q → motive (p + q))
    (mono : ∀ (n : ℕ) (a : k), motive (monomial δ n a)) : motive p :=
  Finsupp.induction_linear p zero add mono

theorem C_mul_monomial (a : k) (n : ℕ) (b : k) :
    C δ a * monomial δ n b = monomial δ n (a * b) := by
  rw [monomial_eq, monomial_eq, ← mul_assoc, ← map_mul]

theorem X_mul_monomial (n : ℕ) (b : k) :
    X δ * monomial δ n b = monomial δ (n + 1) (σ b) + monomial δ n (δ b) := by
  rw [monomial_eq, ← mul_assoc, X_mul_C, add_mul, mul_assoc, ← pow_succ', monomial_eq,
    monomial_eq]

/-! ### The universal property -/

variable {S : Type v} [Ring S] (f : k →+* S) (s : S)

/-- The additive map underlying `OrePoly.lift`: `Σ aₙ tⁿ ↦ Σ f(aₙ) sⁿ`. -/
noncomputable def liftAux : OrePoly δ →+ S :=
  Finsupp.liftAddHom fun n => (AddMonoidHom.mulRight (s ^ n)).comp (f : k →+ S)

@[simp] theorem liftAux_monomial (n : ℕ) (a : k) :
    liftAux δ f s (monomial δ n a) = f a * s ^ n := by
  change Finsupp.liftAddHom (fun n => (AddMonoidHom.mulRight (s ^ n)).comp (f : k →+ S))
      (Finsupp.single n a) = _
  rw [Finsupp.liftAddHom_apply, Finsupp.sum_single_index]
  · rfl
  · simp

theorem liftAux_C (a : k) : liftAux δ f s (C δ a) = f a := by
  rw [C_apply, liftAux_monomial, pow_zero, mul_one]

variable (hs : ∀ a, s * f a = f (σ a) * s + f (δ a))
include hs

omit hs in
theorem liftAux_C_mul (a : k) (q : OrePoly δ) :
    liftAux δ f s (C δ a * q) = f a * liftAux δ f s q := by
  induction q using induction_linear with
  | zero => rw [mul_zero, map_zero, mul_zero]
  | add q₁ q₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, mul_add]
  | mono n b => rw [C_mul_monomial, liftAux_monomial, liftAux_monomial, map_mul, mul_assoc]

theorem liftAux_X_mul (q : OrePoly δ) :
    liftAux δ f s (X δ * q) = s * liftAux δ f s q := by
  induction q using induction_linear with
  | zero => rw [mul_zero, map_zero, mul_zero]
  | add q₁ q₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, mul_add]
  | mono n b =>
      rw [X_mul_monomial, map_add, liftAux_monomial, liftAux_monomial, liftAux_monomial,
        ← mul_assoc, hs b, add_mul, pow_succ', ← mul_assoc]

theorem liftAux_X_pow_mul (n : ℕ) (q : OrePoly δ) :
    liftAux δ f s (X δ ^ n * q) = s ^ n * liftAux δ f s q := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, liftAux_X_mul δ f s hs, ih, pow_succ', mul_assoc]

theorem liftAux_mul (p q : OrePoly δ) :
    liftAux δ f s (p * q) = liftAux δ f s p * liftAux δ f s q := by
  induction p using induction_linear with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add p₁ p₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, add_mul]
  | mono n a =>
      rw [monomial_eq, mul_assoc, liftAux_C_mul δ f s, liftAux_X_pow_mul δ f s hs,
        ← monomial_eq, liftAux_monomial, ← mul_assoc]

/-- **The universal property of `k[t; σ, δ]`**: a ring hom `f : k →+* S` together with an `s : S`
obeying `s · f a = f (σ a) · s + f (δ a)` extends (uniquely, `OrePoly.ringHom_ext`) to a ring hom
`k[t; σ, δ] →+* S` sending `t` to `s`. -/
noncomputable def lift : OrePoly δ →+* S where
  __ := liftAux δ f s
  map_one' := by
    change liftAux δ f s (monomial δ 0 1) = 1
    rw [liftAux_monomial, map_one, pow_zero, mul_one]
  map_mul' := liftAux_mul δ f s hs

@[simp] theorem lift_monomial (n : ℕ) (a : k) : lift δ f s hs (monomial δ n a) = f a * s ^ n :=
  liftAux_monomial δ f s n a

@[simp] theorem lift_C (a : k) : lift δ f s hs (C δ a) = f a := liftAux_C δ f s a

@[simp] theorem lift_X : lift δ f s hs (X δ) = s := by
  change liftAux δ f s (monomial δ 1 1) = s
  rw [liftAux_monomial, map_one, pow_one, one_mul]

omit hs in
/-- Two ring homs out of `k[t; σ, δ]` agreeing on the constants and on `t` are equal. -/
theorem ringHom_ext {F G : OrePoly δ →+* S} (hC : ∀ a, F (C δ a) = G (C δ a))
    (hX : F (X δ) = G (X δ)) : F = G := by
  refine RingHom.ext fun p => ?_
  induction p using induction_linear with
  | zero => rw [map_zero, map_zero]
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | mono n a => rw [monomial_eq, map_mul, map_pow, map_mul, map_pow, hC, hX]

end OrePoly

/-! ### Two ring homs out of `SkewPolynomial` -/

/-- Two ring homs out of `k[Y; φ]` agreeing on the constants and on `Y` are equal. -/
theorem SkewPolynomial.ringHom_ext {k : Type u} [Ring k]
    [MulSemiringAction (Multiplicative ℕ) k] {S : Type v} [Ring S]
    {F G : _root_.SkewPolynomial k →+* S}
    (hC : ∀ a, F (_root_.SkewPolynomial.CRingHom a) = G (_root_.SkewPolynomial.CRingHom a))
    (hX : F _root_.SkewPolynomial.X = G _root_.SkewPolynomial.X) : F = G := by
  refine RingHom.ext fun p => ?_
  induction p using _root_.SkewPolynomial.induction with
  | h0 => rw [map_zero, map_zero]
  | ha n r q _ _ ih =>
      have hmon : (_root_.SkewPolynomial.monomial n r : _root_.SkewPolynomial k)
          = _root_.SkewPolynomial.CRingHom r * _root_.SkewPolynomial.X ^ n := by
        rw [_root_.SkewPolynomial.CRingHom_eq_C, ← _root_.SkewPolynomial.monomial_one_right_eq_X_pow,
          _root_.SkewPolynomial.C_mul_monomial, mul_one]
      rw [map_add, map_add, ih, hmon, map_mul, map_mul, map_pow, map_pow, hC, hX]

/-! ### The inner case -/

namespace OrePoly

variable {k : Type u} [Ring k] [MulSemiringAction (Multiplicative ℕ) k] {σ : k →+* k}
  (hφ : (SkewPolynomial.φ : k →+* k) = σ) {δ : OreDerivation k σ} {c : k}
  (hδ : ∀ a, δ a = σ a * c - c * a)
include hδ

omit [MulSemiringAction (Multiplicative ℕ) k] in
/-- `s = t + c` commutes with the coefficients by the *untwisted* rule `s·a = σ(a)·s`. -/
theorem X_add_C_mul_C (a : k) : (X δ + C δ c) * C δ a = C δ (σ a) * (X δ + C δ c) := by
  rw [add_mul, X_mul_C, ← map_mul, mul_add, ← map_mul, add_assoc, ← map_add, hδ, sub_add_cancel]

omit [MulSemiringAction (Multiplicative ℕ) k] in
theorem X_add_C_pow_mul_C (n : ℕ) (a : k) :
    (X δ + C δ c) ^ n * C δ a = C δ ((⇑σ)^[n] a) * (X δ + C δ c) ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, mul_assoc, X_add_C_mul_C hδ, ← mul_assoc, ih, mul_assoc, ← pow_succ,
        Function.iterate_succ_apply]

include hφ

/-- `k[Y; φ] →+* k[t; σ, δ]`, `Y ↦ t + c`. -/
noncomputable def ofSkew : SkewPolynomial k →+* OrePoly δ :=
  SkewMonoidAlgebra.liftNCRingHom (C δ) (powersHom (OrePoly δ) (X δ + C δ c)) (by
    intro a y
    have h : (y • a : k) = (⇑σ)^[y.toAdd] a := by
      rw [← hφ, SkewPolynomial.φ_iterate_apply]
      rfl
    have hg : (powersHom (OrePoly δ) (X δ + C δ c)) y = (X δ + C δ c) ^ y.toAdd := rfl
    rw [h, hg, ← X_add_C_pow_mul_C hδ])

@[simp] theorem ofSkew_C (a : k) : ofSkew hφ hδ (SkewPolynomial.CRingHom a) = C δ a := by
  change SkewMonoidAlgebra.liftNC ((C δ : k →+* OrePoly δ) : k →+ OrePoly δ)
    (powersHom (OrePoly δ) (X δ + C δ c)) (SkewMonoidAlgebra.single 1 a) = _
  rw [SkewMonoidAlgebra.liftNC_single]
  change C δ a * (X δ + C δ c) ^ (0 : ℕ) = C δ a
  rw [pow_zero, mul_one]

@[simp] theorem ofSkew_X :
    ofSkew hφ hδ (SkewPolynomial.X : SkewPolynomial k) = X δ + C δ c := by
  change SkewMonoidAlgebra.liftNC ((C δ : k →+* OrePoly δ) : k →+ OrePoly δ)
    (powersHom (OrePoly δ) (X δ + C δ c)) (SkewMonoidAlgebra.single (Multiplicative.ofAdd 1) 1) = _
  rw [SkewMonoidAlgebra.liftNC_single]
  change C δ 1 * (X δ + C δ c) ^ (1 : ℕ) = _
  rw [map_one, one_mul, pow_one]

/-- `k[t; σ, δ] →+* k[Y; φ]`, `t ↦ Y - c`. -/
noncomputable def toSkew : OrePoly δ →+* SkewPolynomial k :=
  lift δ SkewPolynomial.CRingHom (SkewPolynomial.X - SkewPolynomial.CRingHom c) (by
    intro a
    have hX : (SkewPolynomial.X : SkewPolynomial k) * SkewPolynomial.CRingHom a
        = SkewPolynomial.CRingHom (σ a) * SkewPolynomial.X := by
      rw [← hφ, SkewPolynomial.CRingHom_eq_C, SkewPolynomial.CRingHom_eq_C,
        ← SkewPolynomial.monomial_one_one_eq_X, SkewPolynomial.monomial_mul_C,
        SkewPolynomial.C_mul_monomial, one_mul, mul_one, Function.iterate_one]
    rw [sub_mul, hX, mul_sub, hδ, map_sub, map_mul, map_mul]
    abel)

@[simp] theorem toSkew_C (a : k) : toSkew hφ hδ (C δ a) = SkewPolynomial.CRingHom a :=
  lift_C δ _ _ _ a

@[simp] theorem toSkew_X :
    toSkew hφ hδ (X δ) = SkewPolynomial.X - SkewPolynomial.CRingHom c :=
  lift_X δ _ _ _

theorem ofSkew_comp_toSkew :
    (ofSkew hφ hδ).comp (toSkew hφ hδ) = RingHom.id (OrePoly δ) := by
  refine ringHom_ext δ (fun a => ?_) ?_
  · rw [RingHom.comp_apply, toSkew_C, ofSkew_C, RingHom.id_apply]
  · rw [RingHom.comp_apply, toSkew_X, map_sub, ofSkew_X, ofSkew_C, add_sub_cancel_right,
      RingHom.id_apply]

theorem toSkew_comp_ofSkew :
    (toSkew hφ hδ).comp (ofSkew hφ hδ) = RingHom.id (SkewPolynomial k) := by
  refine SkewPolynomial.ringHom_ext (fun a => ?_) ?_
  · rw [RingHom.comp_apply, ofSkew_C, toSkew_C, RingHom.id_apply]
  · rw [RingHom.comp_apply, ofSkew_X, map_add, toSkew_X, toSkew_C, sub_add_cancel,
      RingHom.id_apply]

/-- **An Ore extension by an inner `σ`-derivation is a plain skew polynomial ring**:
`k[t; σ, δ] ≅ k[s; σ]` via `s = t + c`, where `δ(a) = σ(a)c - ca`. -/
noncomputable def equivSkewOfInner : OrePoly δ ≃+* SkewPolynomial k where
  toFun := toSkew hφ hδ
  invFun := ofSkew hφ hδ
  left_inv p := RingHom.congr_fun (ofSkew_comp_toSkew hφ hδ) p
  right_inv p := RingHom.congr_fun (toSkew_comp_ofSkew hφ hδ) p
  map_mul' := map_mul _
  map_add' := map_add _

end OrePoly

/-! ### Consequences for `k[t; σ, δ]` with `δ` inner and `k` a division ring

Stated without any `MulSemiringAction` in sight: each proof registers `σ.powersMulSemiringAction` locally,
transports along `equivSkewOfInner`, and uses the `SkewPolynomial` theory. -/

namespace OrePoly

variable {k : Type u} [DivisionRing k] {σ : k →+* k} {δ : OreDerivation k σ} {c : k}
  (hδ : ∀ a, δ a = σ a * c - c * a)
include hδ

/-- `k[t; σ, δ]` is a **domain** when `δ` is inner and `k` is a division ring. -/
theorem isDomain_of_inner : IsDomain (OrePoly δ) := by
  let _inst := σ.powersMulSemiringAction
  have hφ : (SkewPolynomial.φ : k →+* k) = σ := phi_powersMulSemiringAction σ
  have : IsDomain (SkewPolynomial k) :=
    SkewPolynomial.isDomain_of_injective (by rw [hφ]; exact σ.injective)
  exact (equivSkewOfInner hφ hδ).toMulEquiv.isDomain_iff.mpr inferInstance

/-- `k[t; σ, δ]` is a **left principal ideal ring** when `δ` is inner and `k` is a division
ring. -/
theorem isPrincipalIdealRing_of_inner : IsPrincipalIdealRing (OrePoly δ) := by
  let _inst := σ.powersMulSemiringAction
  have hφ : (SkewPolynomial.φ : k →+* k) = σ := phi_powersMulSemiringAction σ
  have : IsPrincipalIdealRing (SkewPolynomial k) :=
    SkewPolynomial.isPrincipalIdealRing_of_injective (by rw [hφ]; exact σ.injective)
  exact IsPrincipalIdealRing.of_surjective (equivSkewOfInner hφ hδ).symm
    (equivSkewOfInner hφ hδ).symm.surjective

/-- **`s = t + c` is a nonzero non-unit of `k[t; σ, δ]`** when `δ` is inner and `k` is a division
ring: it corresponds to `SkewPolynomial.X` under `equivSkewOfInner`, which is a nonzero non-unit
of `k[Y; σ]` since `σ` (a ring hom out of a division ring) is injective. -/
theorem X_add_C_ne_zero : (X δ + C δ c : OrePoly δ) ≠ 0 := by
  let _inst := σ.powersMulSemiringAction
  have hφ : (SkewPolynomial.φ : k →+* k) = σ := phi_powersMulSemiringAction σ
  intro hc
  refine SkewPolynomial.X_ne_zero (R := k) ?_
  have := congrArg (toSkew hφ hδ) hc
  rwa [map_add, toSkew_X, toSkew_C, sub_add_cancel, map_zero] at this

theorem not_isUnit_X_add_C : ¬ IsUnit (X δ + C δ c : OrePoly δ) := by
  let _inst := σ.powersMulSemiringAction
  have hφ : (SkewPolynomial.φ : k →+* k) = σ := phi_powersMulSemiringAction σ
  intro h
  refine SkewPolynomial.not_isUnit_X (R := k) (by rw [hφ]; exact σ.injective) ?_
  have hu := h.map (toSkew hφ hδ)
  rwa [map_add, toSkew_X, toSkew_C, sub_add_cancel] at hu

/-- `k[t; σ, δ]` is **not** a right principal ideal ring when `δ` is inner and the twist `σ` is
not surjective. -/
theorem not_isPrincipalIdealRing_op_of_inner (hσ : ¬ Function.Surjective σ) :
    ¬ IsPrincipalIdealRing (OrePoly δ)ᵐᵒᵖ := by
  let _inst := σ.powersMulSemiringAction
  have hφ : (SkewPolynomial.φ : k →+* k) = σ := phi_powersMulSemiringAction σ
  intro hPIR
  refine SkewPolynomial.not_isPrincipalIdealRing_op_of_not_surjective (D := k) ?_ ?_
  · rw [hφ]; exact hσ
  · exact IsPrincipalIdealRing.of_surjective (RingEquiv.op (equivSkewOfInner hφ hδ))
      (RingEquiv.op (equivSkewOfInner hφ hδ)).surjective

end OrePoly

end DartLean
