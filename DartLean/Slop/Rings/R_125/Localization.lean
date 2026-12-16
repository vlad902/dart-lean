module

public import DartLean.Slop.Rings.R_125.LocalizationDetection
public import DartLean.Slop.Rings.R_125.Properties
public import DartLean.Slop.Rings.R_66.DifferentialModel
public import DartLean.Slop.OreExtension.WeylRationalDerivative
public import DartLean.Slop.OreExtension.DifferentialPolynomialMap
public import DartLean.Slop.Localization.OreChart

@[expose] public section

/-! # Localizing the second Weyl algebra in its second Weyl pair -/

namespace DartLean.R_125

open Polynomial

abbrev F := RatFunc ℚ

/-- Differentiation of the rational-function coefficients in the first Weyl algebra. -/
noncomputable def localizedDerivative : RingDerivation (WeylK.A1 F) := WeylK.weylD (WeylK.rationalDerivative ℚ)

/-- The differential Ore extension after inverting the second polynomial variable's denominators. -/
abbrev Localized := DiffPoly localizedDerivative

noncomputable def scalar : F →+* WeylK.A1 F := WeylPair.ι F

noncomputable def rationalVariable : WeylK.A1 F := scalar (algebraMap ℚ[X] F X)

theorem firstPairBase_compatible (p : ℚ[X]) :
    Polynomial.mapRingHom (algebraMap ℚ F) (WeylK.dq ℚ p) =
      WeylK.dq F (Polynomial.mapRingHom (algebraMap ℚ F) p) :=
  (derivative_map p (algebraMap ℚ F)).symm

noncomputable def firstPairBase : WeylK.A1 ℚ →+* WeylK.A1 F :=
  DiffPoly.mapCoefficients (Polynomial.mapRingHom (algebraMap ℚ F))
    firstPairBase_compatible

noncomputable def firstPair : R_66 →+* WeylK.A1 F :=
  firstPairBase.comp R_66.differentialModelEquiv.symm.toRingHom

theorem scalar_central (a : F) (b : WeylK.A1 F) : b * scalar a = scalar a * b :=
  WeylK.C_C_central a b

theorem rational_algebraMap_C (a : ℚ) :
    algebraMap ℚ[X] F (C a) = algebraMap ℚ F a :=
  DFunLike.congr_fun (Subsingleton.elim ((algebraMap ℚ[X] F).comp C) (algebraMap ℚ F)) a

theorem rationalDerivative_constant (a : ℚ) :
    WeylK.rationalDerivative ℚ (algebraMap ℚ F a) = 0 := by
  rw [← rational_algebraMap_C]
  rw [WeylK.rationalDerivative_algebraMap, WeylK.dq_apply, derivative_C, map_zero]

theorem localizedDerivative_firstPair (a : R_66) : localizedDerivative (firstPair a) = 0 := by
  change localizedDerivative (firstPairBase (R_66.differentialModelEquiv.symm a)) = 0
  generalize R_66.differentialModelEquiv.symm a = p
  induction p using DiffPoly.induction_on' with
  | h0 => simp
  | hadd f g hf hg => rw [map_add, localizedDerivative.map_add, hf, hg, zero_add]
  | hmon n b =>
    unfold firstPairBase
    rw [map_mul, map_pow, DiffPoly.mapCoefficients_C, DiffPoly.mapCoefficients_X]
    have hn (n : ℕ) : localizedDerivative (DiffPoly.X (WeylK.dq F) ^ n) = 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, localizedDerivative.leibniz, ih]
        unfold localizedDerivative
        rw [WeylK.weylD_X, zero_mul, mul_zero, zero_add]
    rw [localizedDerivative.leibniz, hn, mul_zero, add_zero]
    unfold localizedDerivative
    rw [WeylK.weylD_C]
    suffices h : WeylK.polyD (WeylK.rationalDerivative ℚ) (b.map (algebraMap ℚ F)) = 0 by
      change DiffPoly.C (WeylK.dq F) (WeylK.polyD (WeylK.rationalDerivative ℚ) (b.map (algebraMap ℚ F))) * _ = 0
      rw [h, map_zero, zero_mul]
    ext i
    rw [WeylK.coeff_polyD, coeff_map, coeff_zero, rationalDerivative_constant]

theorem localizedDerivative_rationalVariable : localizedDerivative rationalVariable = 1 := by
  change WeylK.weylD (WeylK.rationalDerivative ℚ)
    (DiffPoly.C (WeylK.dq F) (C (algebraMap ℚ[X] F X))) = 1
  rw [WeylK.weylD_C, WeylK.polyD_C, WeylK.rationalDerivative_algebraMap,
    WeylK.dq_apply, derivative_X, map_one, map_one, map_one]

/-- Evaluate the central second variable in the rational-function coefficients. -/
noncomputable def coefficientMap : R_66[X] →+* WeylK.A1 F :=
  eval₂RingHom' firstPair rationalVariable fun a => scalar_central _ (firstPair a)

theorem coefficientMap_C (a : R_66) : coefficientMap (C a) = firstPair a :=
  eval₂_C _ _

theorem coefficientMap_X : coefficientMap X = rationalVariable := eval₂_X _ _

theorem coefficientMap_derivative (p : R_66[X]) :
    coefficientMap (derivative p) = localizedDerivative (coefficientMap p) := by
  change coefficientMap (Polynomial.derivative p) = localizedDerivative (coefficientMap p)
  have hp (n : ℕ) :
      localizedDerivative (coefficientMap (X ^ n)) =
      coefficientMap (Polynomial.derivative (X ^ n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      rw [map_mul coefficientMap, localizedDerivative.leibniz, ih, derivative_mul,
        derivative_X, map_add, map_mul, map_mul, map_one, coefficientMap_X, localizedDerivative_rationalVariable]
  induction p using Polynomial.induction_on' with
  | add p q hp' hq' => rw [derivative_add, map_add, hp', hq', map_add, localizedDerivative.map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul, map_mul, map_mul,
      localizedDerivative.leibniz, coefficientMap_C, localizedDerivative_firstPair,
      zero_mul, zero_add, hp]

/-- The canonical map into the differential polynomial localization. -/
noncomputable def toLocalized : R_125 →+* Localized :=
  DiffPoly.mapCoefficients coefficientMap coefficientMap_derivative

theorem toLocalized_injective : Function.Injective toLocalized := by
  let : IsSimpleRing R_125 := P_3_R_125
  exact (IsSimpleRing.injective_ringHom_or_subsingleton_codomain
    toLocalized).resolve_right (not_subsingleton Localized)

theorem firstPair_scalar (a : ℚ) :
    firstPair (algebraMap ℚ R_66 a) = scalar (algebraMap ℚ F a) := by
  have he : R_66.differentialModelEquiv.symm (algebraMap ℚ R_66 a) =
      DiffPoly.C (WeylK.dq ℚ) (C a) := by
    apply R_66.differentialModelEquiv.injective
    rw [RingEquiv.apply_symm_apply]
    change _ = R_66.ofDifferentialModel _
    rw [R_66.ofDifferentialModel_C]
    simp [R_66.Ymap]
  change firstPairBase (R_66.differentialModelEquiv.symm (algebraMap ℚ R_66 a)) = _
  rw [he, firstPairBase, DiffPoly.mapCoefficients_C]
  change DiffPoly.C (WeylK.dq F) ((C a).map (algebraMap ℚ F)) =
    DiffPoly.C (WeylK.dq F) (C (algebraMap ℚ F a))
  rw [map_C]

theorem coefficientMap_rat (p : ℚ[X]) :
    coefficientMap (p.map (algebraMap ℚ R_66)) = scalar (algebraMap ℚ[X] F p) := by
  have he : coefficientMap.comp (Polynomial.mapRingHom (algebraMap ℚ R_66)) =
      scalar.comp (algebraMap ℚ[X] F) := by
    apply Polynomial.ringHom_ext
    · intro a
      change coefficientMap ((C a).map (algebraMap ℚ R_66)) = _
      rw [map_C, coefficientMap_C, firstPair_scalar]
      change _ = scalar (algebraMap ℚ[X] F (C a))
      rw [rational_algebraMap_C]
    · change coefficientMap (X.map (algebraMap ℚ R_66)) = _
      rw [map_X, coefficientMap_X]
      rfl
  exact DFunLike.congr_fun he p

theorem aeval_x₂ (p : ℚ[X]) :
    aeval x₂ p = DiffPoly.C derivative (p.map (algebraMap ℚ R_66)) := by
  have he : (aeval x₂).toRingHom =
      (DiffPoly.C derivative).comp (Polynomial.mapRingHom (algebraMap ℚ R_66)) := by
    apply Polynomial.ringHom_ext
    · intro a
      change aeval x₂ (C a) = DiffPoly.C derivative ((C a).map (algebraMap ℚ R_66))
      rw [aeval_C, map_C]
      rfl
    · change aeval x₂ X = DiffPoly.C derivative (X.map (algebraMap ℚ R_66))
      rw [aeval_X, map_X]
      rfl
  exact DFunLike.congr_fun he p

theorem isUnit_toLocalized (s : xDenominators) : IsUnit (toLocalized s) := by
  obtain ⟨p, hp, he⟩ := s.property
  change aeval x₂ p = (s : R_125) at he
  rw [← he, aeval_x₂]
  change IsUnit (DiffPoly.mapCoefficients coefficientMap coefficientMap_derivative
    (DiffPoly.C derivative (p.map (algebraMap ℚ R_66))))
  rw [DiffPoly.mapCoefficients_C, coefficientMap_rat]
  exact ((Ne.isUnit (fun h => nonZeroDivisors.ne_zero hp
    ((IsFractionRing.injective ℚ[X] F) (h.trans (map_zero _).symm)))).map scalar).map
      (DiffPoly.C localizedDerivative)

theorem coefficientMap_range_firstVariable :
    DiffPoly.C (WeylK.dq F) X ∈ coefficientMap.range := by
  refine ⟨C (R_66.differentialModelEquiv (DiffPoly.C (WeylK.dq ℚ) X)), ?_⟩
  rw [coefficientMap_C]
  change firstPairBase (R_66.differentialModelEquiv.symm
    (R_66.differentialModelEquiv (DiffPoly.C (WeylK.dq ℚ) X))) = _
  rw [RingEquiv.symm_apply_apply, firstPairBase, DiffPoly.mapCoefficients_C]
  congr 1
  exact map_X _

theorem coefficientMap_range_firstDerivative :
    DiffPoly.X (WeylK.dq F) ∈ coefficientMap.range := by
  refine ⟨C (R_66.differentialModelEquiv (DiffPoly.X (WeylK.dq ℚ))), ?_⟩
  rw [coefficientMap_C]
  change firstPairBase (R_66.differentialModelEquiv.symm
    (R_66.differentialModelEquiv (DiffPoly.X (WeylK.dq ℚ)))) = _
  rw [RingEquiv.symm_apply_apply, firstPairBase, DiffPoly.mapCoefficients_X]

/-- Every localized coefficient has a polynomial multiple from the original coefficient ring. -/
theorem clear_coefficient (b : WeylK.A1 F) :
    ∃ p : ℚ[X], p ≠ 0 ∧ scalar (algebraMap ℚ[X] F p) * b ∈ coefficientMap.range := by
  let P := fun b : WeylK.A1 F =>
    ∃ p : ℚ[X], p ≠ 0 ∧ scalar (algebraMap ℚ[X] F p) * b ∈ coefficientMap.range
  have hp_add (a b) (ha : P a) (hb : P b) : P (a + b) := by
    obtain ⟨p, hp, hp'⟩ := ha
    obtain ⟨q, hq, hq'⟩ := hb
    have hr (r : ℚ[X]) : scalar (algebraMap ℚ[X] F r) ∈ coefficientMap.range :=
      ⟨r.map (algebraMap ℚ R_66), coefficientMap_rat r⟩
    refine ⟨p * q, mul_ne_zero hp hq, ?_⟩
    rw [mul_add]
    apply add_mem
    · rw [mul_comm p q, map_mul, map_mul, mul_assoc]
      exact mul_mem (hr q) hp'
    · rw [map_mul, map_mul, mul_assoc]
      exact mul_mem (hr p) hq'
  have hp_mul (a b) (ha : P a) (hb : b ∈ coefficientMap.range) : P (a * b) := by
    obtain ⟨p,hp,hp'⟩ := ha
    exact ⟨p, hp, by rw [← mul_assoc]; exact mul_mem hp' hb⟩
  have hp_zero : P 0 := ⟨1, one_ne_zero, by rw [mul_zero]; exact zero_mem _⟩
  have hp_scalar (c : F) : P (scalar c) := by
    refine ⟨c.denom, RatFunc.denom_ne_zero _, ?_⟩
    rw [← map_mul, mul_comm]
    have hn : algebraMap ℚ[X] F c.denom ≠ 0 := by
      simpa only [map_zero] using (IsFractionRing.injective ℚ[X] F).ne (RatFunc.denom_ne_zero c)
    have he := (div_eq_iff hn).mp (RatFunc.num_div_denom c)
    rw [← he]
    exact ⟨c.num.map (algebraMap ℚ R_66), coefficientMap_rat c.num⟩
  change P b
  induction b using DiffPoly.induction_on' with
  | h0 => exact hp_zero
  | hadd a b ha hb => exact hp_add a b ha hb
  | hmon n a =>
    apply hp_mul _ _ _ (pow_mem coefficientMap_range_firstDerivative n)
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add]
      exact hp_add _ _ ha hb
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact hp_mul _ _ (hp_scalar c) (pow_mem coefficientMap_range_firstVariable n)

/-- The nonzero polynomials in the second variable, viewed in the coefficient ring. -/
noncomputable def coefficientDenominators : Submonoid R_66[X] :=
  (nonZeroDivisors ℚ[X]).map (Polynomial.mapRingHom (algebraMap ℚ R_66))

theorem clear_coefficient_left (b : WeylK.A1 F) :
    ∃ s : coefficientDenominators, ∃ a : R_66[X], coefficientMap s * b = coefficientMap a := by
  obtain ⟨p, hp, a, ha⟩ := clear_coefficient b
  refine ⟨⟨p.map (algebraMap ℚ R_66), p, mem_nonZeroDivisors_iff_ne_zero.mpr hp, rfl⟩,
    a, ?_⟩
  rw [coefficientMap_rat, ha]

theorem clear_coefficient_right (b : WeylK.A1 F) :
    ∃ s : coefficientDenominators, ∃ a : R_66[X], b * coefficientMap s = coefficientMap a := by
  obtain ⟨s,a,ha⟩ := clear_coefficient_left b
  obtain ⟨p, _, hp⟩ := s.property
  refine ⟨s,a,?_⟩
  rw [← ha]
  change p.map (algebraMap ℚ R_66) = (s : R_66[X]) at hp
  rw [← hp, coefficientMap_rat]
  exact scalar_central _ _

theorem C_mem_xDenominators (s : coefficientDenominators) :
    DiffPoly.C derivative (s : R_66[X]) ∈ xDenominators := by
  obtain ⟨p, hp, he⟩ := s.property
  exact ⟨p, hp, by
    change aeval x₂ p = _
    change p.map (algebraMap ℚ R_66) = (s : R_66[X]) at he
    rw [aeval_x₂, he]⟩

/-- The differential Ore extension over the first Weyl algebra with rational-function
coefficients is the Ore localization at the nonzero polynomials in the second variable. -/
noncomputable def xChart : OreChart xDenominators Localized where
  hom := toLocalized
  injective := toLocalized_injective
  isUnit := isUnit_toLocalized
  leftFraction b := by
    obtain ⟨s,a,ha⟩ := DiffPoly.exists_left_coefficient_denominator coefficientMap
      coefficientMap_derivative coefficientDenominators clear_coefficient_left b
    exact ⟨⟨DiffPoly.C derivative s, C_mem_xDenominators s⟩, a, ha⟩

/-- The Fourier transform identifies the corresponding localization at the derivative. -/
noncomputable def dChart : OreChart dDenominators Localized := xChart.comp fourier

theorem rightFractions_xChart (b : Localized) :
    ∃ d : R_125, IsUnit (xChart.hom d) ∧ ∃ a : R_125, b * xChart.hom d = xChart.hom a := by
  have hc (s t : coefficientDenominators) : Commute (s : R_66[X]) (t : R_66[X]) := by
    obtain ⟨p, _, hp⟩ := s.property
    obtain ⟨q, _, hq⟩ := t.property
    rw [← hp, ← hq]
    exact (Commute.all p q).map (Polynomial.mapRingHom (algebraMap ℚ R_66))
  obtain ⟨s,a,ha⟩ := DiffPoly.exists_right_coefficient_denominator coefficientMap
    coefficientMap_derivative coefficientDenominators hc clear_coefficient_right b
  exact ⟨DiffPoly.C derivative s, xChart.isUnit ⟨_, C_mem_xDenominators s⟩, a, ha⟩

theorem rightFractions_dChart (b : Localized) :
    ∃ d : R_125, IsUnit (dChart.hom d) ∧ ∃ a : R_125, b * dChart.hom d = dChart.hom a :=
  xChart.rightFractions_comp fourier rightFractions_xChart b

end DartLean.R_125
