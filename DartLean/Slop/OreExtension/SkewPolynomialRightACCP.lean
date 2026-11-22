module

public import DartLean.Slop.OreExtension.SkewPolynomialDegree
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

/-! # ACC on principal right ideals of `R[Y; α]` when `α(c)` is a multiple of `c`

Let `R` be a commutative domain with ACC on principal ideals (`WfDvdMonoid`), `α` an injective
endomorphism with `α(c) ∈ R c` for every `c`.  Then `B = R[Y; α]` satisfies ACC on principal
**right** ideals (`P_88_right_of_dvd_phi`).

If `aB ⊊ a'B` with `a ≠ 0`, then `a = a' b` with `b` a non-unit.  Degrees add (`B` is a domain);
if `deg b = 0` then `b = c` is a non-unit constant and the leading coefficients satisfy
`lead a = lead a' · αᵈ(c)`, where `αᵈ(c) ∈ R c` is again a non-unit.  So
`(deg a', lead a') < (deg a, lead a)` lexicographically for `<` on `ℕ` and strict divisibility on
`R`, a well-founded order.

For Bergman's ring (`RING_000073`, `R = 𝒪`) this uses the leading coefficient in place of a
valuation-sum argument. -/

namespace DartLean

namespace SkewRightACCP

open _root_.SkewPolynomial MulOpposite DartLean.SkewPolynomial

variable {R : Type*} [CommRing R] [IsDomain R] [MulSemiringAction (Multiplicative ℕ) R]

omit [IsDomain R] in
theorem exists_iterate_eq_mul (hw : ∀ c : R, ∃ w, (φ : R →+* R) c = w * c) (m : ℕ) (c : R) :
    ∃ w, (⇑(φ : R →+* R))^[m] c = w * c := by
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨w, hw'⟩ := ih
    obtain ⟨v, hv⟩ := hw ((⇑(φ : R →+* R))^[m] c)
    exact ⟨v * w, by rw [Function.iterate_succ_apply', hv, hw', mul_assoc]⟩

/-- The order: smaller degree, or equal degree and strictly smaller leading coefficient. -/
def Prec (a' a : SkewPolynomial R) : Prop :=
  Prod.Lex (· < ·) DvdNotUnit (natDegree a', leadingCoeff a') (natDegree a, leadingCoeff a)

omit [IsDomain R] [MulSemiringAction (Multiplicative ℕ) R] in
theorem prec_wf [WfDvdMonoid R] : WellFounded (Prec (R := R)) :=
  InvImage.wf (fun a : SkewPolynomial R => (natDegree a, leadingCoeff a))
    (WellFounded.prod_lex wellFounded_lt wellFounded_dvdNotUnit)

theorem prec_of_eq_mul (hφ : Function.Injective (φ : R →+* R))
    (hw : ∀ c : R, ∃ w, (φ : R →+* R) c = w * c) {a a' b : SkewPolynomial R} (ha : a ≠ 0)
    (hab : a = a' * b) (hb : ¬ IsUnit b) : Prec a' a := by
  have ha' : a' ≠ 0 := by rintro rfl; exact ha (by rw [hab, zero_mul])
  have hb0 : b ≠ 0 := by rintro rfl; exact ha (by rw [hab, mul_zero])
  have hdeg := natDegree_mul hφ ha' hb0
  rw [← hab] at hdeg
  unfold Prec
  rcases Nat.eq_zero_or_pos (natDegree b) with hb' | hb'
  · rw [Prod.lex_def]
    right
    refine ⟨by simp only; omega, leadingCoeff_ne_zero ha', ?_⟩
    have hbC := eq_C_of_natDegree_eq_zero hb'
    obtain ⟨w, hwc⟩ := exists_iterate_eq_mul hw (natDegree a') (coeff b 0)
    refine ⟨(⇑(φ : R →+* R))^[natDegree a'] (leadingCoeff b), fun hu => hb ?_, ?_⟩
    · rw [leadingCoeff, hb', hwc] at hu
      rw [hbC]
      exact (isUnit_of_mul_isUnit_right hu).map (CRingHom : R →+* SkewPolynomial R)
    · simp only
      rw [hab, leadingCoeff_mul hφ ha' hb0]
  · rw [Prod.lex_def]
    left
    simp only
    omega

variable [WfDvdMonoid R]

/-- **ACC on principal right ideals of `R[Y; α]`** (`R` a commutative domain with ACC on
principal ideals, `α` injective with `α(c) ∈ R c`). -/
theorem P_88_right_of_dvd_phi (hφ : Function.Injective (φ : R →+* R))
    (hw : ∀ c : R, ∃ w, (φ : R →+* R) c = w * c) : P_88.right (SkewPolynomial R) := by
  have : IsDomain (SkewPolynomial R) := isDomain_of_injective hφ
  set P := {I : Ideal (SkewPolynomial R)ᵐᵒᵖ // I.IsPrincipal}
  let gen : P → SkewPolynomial R := fun I =>
    unop (@Submodule.IsPrincipal.generator _ _ _ _ _ I.val I.property)
  have hgen : ∀ I : P, I.val = Ideal.span {op (gen I)} := fun I =>
    (@Submodule.IsPrincipal.span_singleton_generator _ _ _ _ _ I.val I.property).symm
  have hgen0 : ∀ I : P, gen I = 0 → I.val = ⊥ := fun I h => by
    rw [hgen I, h, op_zero, Ideal.span_singleton_eq_bot]
  -- the key step: a strictly larger principal right ideal has a `Prec`-smaller generator
  have hstep : ∀ I J : P, I < J → gen I ≠ 0 → Prec (gen J) (gen I) := by
    intro I J hIJ hI
    have hlt : I.val < J.val := hIJ
    have hmem : op (gen I) ∈ J.val := hlt.le (by rw [hgen I]; exact Ideal.mem_span_singleton_self _)
    rw [hgen J, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    refine prec_of_eq_mul hφ hw hI (b := unop s) ?_ fun hu => hlt.not_ge ?_
    · rw [← unop_op (gen I), ← hs, unop_mul, unop_op]
    · obtain ⟨u, hu⟩ := hu
      rw [hgen J, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, hgen I,
        Ideal.mem_span_singleton']
      refine ⟨op ((u⁻¹ : (SkewPolynomial R)ˣ) : SkewPolynomial R), ?_⟩
      have hI' : gen I = gen J * u := by rw [hu, ← unop_op (gen I), ← hs, unop_mul, unop_op]
      refine unop_injective ?_
      simp only [unop_mul, unop_op, hI', mul_assoc, Units.mul_inv, mul_one]
  have hacc : ∀ a : SkewPolynomial R, ∀ I : P, gen I = a → a ≠ 0 → Acc (· > ·) I := by
    intro a
    induction a using (prec_wf (R := R)).induction with
    | _ a ih =>
      intro I hI ha
      refine Acc.intro I fun J hJ => ?_
      have hJ0 : gen J ≠ 0 := by
        intro h0
        have h1 := hstep I J hJ (hI ▸ ha)
        rw [h0] at h1
        have hJb := hgen0 J h0
        have : I.val < J.val := hJ
        rw [hJb] at this
        exact (not_lt_bot this).elim
      exact ih (gen J) (hI ▸ hstep I J hJ (hI ▸ ha)) J rfl hJ0
  refine ⟨fun I => ?_⟩
  by_cases hI : gen I = 0
  · refine Acc.intro I fun J hJ => ?_
    have hJ0 : gen J ≠ 0 := by
      intro h0
      have : I.val < J.val := hJ
      rw [hgen0 J h0] at this
      exact (not_lt_bot this).elim
    exact hacc (gen J) J rfl hJ0
  · exact hacc (gen I) I rfl hI

end SkewRightACCP

end DartLean
