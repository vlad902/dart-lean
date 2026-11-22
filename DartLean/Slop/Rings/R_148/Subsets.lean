module

public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.Rings.R_148.P_9
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Rings.R_148.P_156

@[expose] public section

namespace DartLean

/-! # DART's recorded subset of `RING_000148` (Ram's Ore extension ring `T[x; σ]`)

DART records `SUBSET_000011` (prime radical) `= {0}`.

This is immediate from `PROP_000009`: `R_148` is a **prime ring** (`P_9_R_148`), so `⊥` is
itself a prime two-sided ideal and the intersection of all prime ideals is `⊥`
(`primeRadical_eq_bot_of_P_9`). -/

@[dart_ring_fact]
theorem R_148_primeRadical_eq : primeRadical R_148 = ⊥ :=
  primeRadical_eq_bot_of_P_9 P_9_R_148

/-- **Nilpotents** of `R_148 = T[Y; σ]` (Ram): the skew polynomials with zero constant term all
of whose coefficients lie in the augmentation ideal of `T`, i.e. `ker aug ∩ ker coeff₀`. -/
theorem R_148_mem_nilpotents_iff (a : R_148) :
    a ∈ nilpotents R_148 ↔ R_148.aug a = 0 ∧ SkewPolynomial.coeff a 0 = 0 :=
  R_148.isNilpotent_iff

/-- `nilpotents R_148` as a set (`R_148_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_148_nilpotents_eq :
    (nilpotents R_148 : Set R_148) = {a : R_148 | R_148.aug a = 0 ∧ SkewPolynomial.coeff a 0 = 0} :=
  Set.ext fun y => R_148_mem_nilpotents_iff (a := y)

/-- **Jacobson radical** of `R_148`: equal to the nil ideal `ker aug ∩ ker coeff₀`.  `⊆` is
`P_22` (via `aug` and the constant coefficient); `⊇` because this is a two-sided nil ideal. -/
theorem R_148_mem_jacobson_iff (a : R_148) :
    a ∈ Ring.jacobson R_148 ↔ R_148.aug a = 0 ∧ SkewPolynomial.coeff a 0 = 0 := by
  constructor
  · intro h
    exact ⟨R_148.aug_eq_zero_of_mem_jacobson h, R_148.coeff_zero_eq_zero_of_mem_jacobson h⟩
  · rintro ⟨h1, h2⟩
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    have hnil : IsNilpotent (y * a) := R_148.isNilpotent_iff.mpr
      ⟨by rw [map_mul, h1, mul_zero], by
        have := map_mul (DartLean.SkewPolynomial.constantCoeffHom (R := R_158)) y a
        rw [DartLean.SkewPolynomial.constantCoeffHom_apply,
          DartLean.SkewPolynomial.constantCoeffHom_apply,
          DartLean.SkewPolynomial.constantCoeffHom_apply, h2, mul_zero] at this
        exact this⟩
    obtain ⟨u, hu⟩ := hnil.isUnit_one_add
    refine ⟨↑u⁻¹, ?_⟩
    have : (↑u⁻¹ : R_148) * (1 + y * a) = 1 := by rw [← hu]; exact u.inv_mul
    have e : (↑u⁻¹ : R_148) * y * a + ↑u⁻¹ - 1 = (↑u⁻¹ : R_148) * (1 + y * a) - 1 := by
      noncomm_ring
    rw [e, this, sub_self]
    exact Submodule.zero_mem _

/-- `Ring.jacobson R_148` as a set (`R_148_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_148_jacobson_eq :
    (Ring.jacobson R_148 : Set R_148) =
      {a : R_148 | R_148.aug a = 0 ∧ SkewPolynomial.coeff a 0 = 0} :=
  Set.ext fun y => R_148_mem_jacobson_iff (a := y)

theorem R_148_coeff_C (t : R_158) (q : ℕ) :
    SkewPolynomial.coeff (SkewPolynomial.C t : SkewPolynomial R_158) q = if q = 0 then t else 0 := by
  rw [← SkewPolynomial.monomial_zero_left, SkewPolynomial.coeff_monomial]
  split_ifs <;> simp_all [eq_comm]

/-- **Units** of `R_148 = T[Y; σ]`: the skew polynomials whose constant term is a nonzero rational
`c` and whose higher coefficients all lie in the augmentation ideal of `T`; i.e. a nonzero rational
plus an element of the nil ideal `ker aug ∩ ker coeff₀`. -/
theorem R_148_mem_units_iff (a : R_148) :
    a ∈ units R_148 ↔
      ∃ c : ℚ, c ≠ 0 ∧ R_148.aug a = SkewPolynomial.C c ∧
        SkewPolynomial.coeff a 0 = R_158.cst c := by
  constructor
  · intro ha
    have ha' : IsUnit a := ha
    obtain ⟨c, hc, hca⟩ := SkewPolynomial.isUnit_iff_eq_C_of_divisionRing.mp
      (ha'.map R_148.aug)
    refine ⟨c, hc, hca, ?_⟩
    have h0 : IsUnit (SkewPolynomial.coeff a 0) := by
      have := ha'.map (DartLean.SkewPolynomial.constantCoeffHom (R := R_158))
      rwa [DartLean.SkewPolynomial.constantCoeffHom_apply] at this
    rw [R_148.eq_cst_of_isUnit h0]
    congr 1
    have := R_148.coeff_aug a 0
    rw [hca] at this
    rw [← this, ← SkewPolynomial.monomial_zero_left, SkewPolynomial.coeff_monomial]
    simp
  · rintro ⟨c, hc, haug, h0⟩
    have hcst : ∀ q r : ℚ, R_158.cst (q * r) = R_158.cst q * R_158.cst r := fun q r => by
      rw [R_158.cst, R_158.cst, R_158.cst, MvPolynomial.C_mul, map_mul]
    have hcstq : ∀ q : ℚ, constantCoeffQuot (R_158.cst q) = q := fun q => by
      rw [R_158.cst, constantCoeffQuot_mk, MvPolynomial.constantCoeff_C]
    let x : R_148 := SkewPolynomial.CRingHom (R_158.cst c)
    let xi : R_148 := SkewPolynomial.CRingHom (R_158.cst c⁻¹)
    have hxxi : x * xi = 1 := by
      simp only [x, xi]
      rw [← map_mul, ← hcst, mul_inv_cancel₀ hc]
      rw [show R_158.cst 1 = 1 by rw [R_158.cst, MvPolynomial.C_1, map_one], map_one]
    have hauxC : ∀ t : R_158, R_148.aug (SkewPolynomial.CRingHom t) =
        SkewPolynomial.C (constantCoeffQuot t) := fun t => by
      refine SkewPolynomial.ext fun q => ?_
      rw [R_148.coeff_aug, SkewPolynomial.CRingHom_eq_C, R_148_coeff_C,
        ← SkewPolynomial.monomial_zero_left, SkewPolynomial.coeff_monomial]
      by_cases hq : q = 0
      · simp [hq]
      · simp [hq, Ne.symm hq]
    have hc0 : ∀ t : R_158, DartLean.SkewPolynomial.constantCoeffHom
        (SkewPolynomial.CRingHom t : SkewPolynomial R_158) = t := fun t => by
      rw [DartLean.SkewPolynomial.constantCoeffHom_apply, SkewPolynomial.CRingHom_eq_C,
        R_148_coeff_C]
      simp
    set n : R_148 := a - x with hn
    have hnil : IsNilpotent (xi * n) := by
      refine R_148.isNilpotent_iff.mpr ⟨?_, ?_⟩
      · rw [map_mul, hn, map_sub, haug, show R_148.aug x = _ from hauxC _, hcstq, sub_self,
          mul_zero]
      · have := map_mul (DartLean.SkewPolynomial.constantCoeffHom (R := R_158)) xi n
        rw [hn, map_sub, show DartLean.SkewPolynomial.constantCoeffHom x = _ from hc0 _,
          DartLean.SkewPolynomial.constantCoeffHom_apply (R := R_158) a, h0,
          sub_self, mul_zero, DartLean.SkewPolynomial.constantCoeffHom_apply] at this
        exact this
    have ha : a = x * (1 + xi * n) := by
      rw [mul_add, mul_one, ← mul_assoc, hxxi, one_mul, hn, add_sub_cancel]
    have hxu : IsUnit x := ⟨⟨x, xi, hxxi, by
      simp only [x, xi]
      rw [← map_mul, ← hcst, inv_mul_cancel₀ hc,
        show R_158.cst 1 = 1 by rw [R_158.cst, MvPolynomial.C_1, map_one], map_one]⟩, rfl⟩
    change IsUnit a
    rw [ha]
    exact hxu.mul hnil.isUnit_one_add

/-- `units R_148` as a set (`R_148_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_148_units_eq :
    (units R_148 : Set R_148) =
      {a : R_148 | ∃ c : ℚ, c ≠ 0 ∧ R_148.aug a = SkewPolynomial.C c ∧ SkewPolynomial.coeff a 0 =
        R_158.cst c} :=
  Set.ext fun y => R_148_mem_units_iff (a := y)

/-! ## Zero divisors of `R_148` (`SUBSET_000009`)

`a` is a zero divisor iff `aug a = 0`, i.e. every coefficient of `a` lies in the augmentation
ideal of `T`.

* `⇐`: the coefficients of `a` only involve finitely many variables `xₚ`, `|p| ≤ B`; a finite
  progression-free `W` in which each such `p` starts a progression `p, p+d, p+2d` with
  `p+d, p+2d ∈ W` (`exists_witness`) gives a nonzero monomial `x^W` killing every coefficient,
  so `C(x^W) · a = 0`.
* `⇒`: if `aug a ≠ 0`, let `K` be the degree of `aug a`.  For `b ≠ 0`, let `d` be the least total
  `T`-degree of a monomial occurring in a coefficient of `b`, and `J` the largest index of a
  coefficient of `b` with a monomial `x^γ` of degree `d`.  Then the coefficient of `x^γ` in
  `(b a)_{J+K}` (and of `x^{γ+K}` in `(a b)_{K+J}`) is `cT_γ(b_J) · aug(a_K) ≠ 0`: lower-degree
  monomials don't exist, and all other index pairs die by the choice of `J` and `K`. -/

namespace R_148

open DartLean.SkewPolynomial in
/-- An element with nonzero augmentation is regular (neither a left nor a right zero divisor). -/
theorem mem_nonZeroDivisors_of_aug_ne_zero {a : SkewPolynomial R_158} (ha : aug a ≠ 0) :
    a ∈ nonZeroDivisors (SkewPolynomial R_158) := by
  classical
  set K := DartLean.SkewPolynomial.natDegree (aug a) with hK
  have haK : constantCoeffQuot (a.coeff K) ≠ 0 := by
    have := DartLean.SkewPolynomial.leadingCoeff_ne_zero ha
    rwa [DartLean.SkewPolynomial.leadingCoeff, coeff_aug] at this
  have haK' : ∀ k, K < k → constantCoeffQuot (a.coeff k) = 0 := fun k hk => by
    rw [← coeff_aug]
    exact DartLean.SkewPolynomial.coeff_eq_zero_of_natDegree_lt hk
  have low : ∀ b : SkewPolynomial R_158, b ≠ 0 → ∃ (d J : ℕ) (γ : ℤ →₀ ℕ), ProgFree γ ∧
      γ.degree = d ∧ cT γ (b.coeff J) ≠ 0 ∧
      (∀ j (β : ℤ →₀ ℕ), β.degree < d → cT β (b.coeff j) = 0) ∧
      (∀ j, J < j → ∀ β : ℤ →₀ ℕ, β.degree = d → cT β (b.coeff j) = 0) := by
    intro b hb
    have hP : ∃ d, ∃ j, ∃ γ : ℤ →₀ ℕ, γ.degree = d ∧ cT γ (b.coeff j) ≠ 0 := by
      obtain ⟨j, hj⟩ := DartLean.SkewPolynomial.exists_coeff_ne_zero hb
      obtain ⟨γ, -, hγ⟩ := exists_cT_ne_zero hj
      exact ⟨_, j, γ, rfl, hγ⟩
    have hmin : ∀ j (β : ℤ →₀ ℕ), β.degree < Nat.find hP → cT β (b.coeff j) = 0 :=
      fun j β hβ => by
        by_contra h
        exact Nat.find_min hP hβ ⟨j, β, rfl, h⟩
    let Q : ℕ → Prop := fun j => ∃ γ : ℤ →₀ ℕ, γ.degree = Nat.find hP ∧ cT γ (b.coeff j) ≠ 0
    have hQbound : ∀ j, Q j → j ≤ DartLean.SkewPolynomial.natDegree b := fun j ⟨γ, _, hγ⟩ =>
      DartLean.SkewPolynomial.le_natDegree_of_ne_zero (fun h => hγ (by rw [h, cT_zero]))
    obtain ⟨j0, hj0⟩ := Nat.find_spec hP
    have hJ : Q (Nat.findGreatest Q (DartLean.SkewPolynomial.natDegree b)) :=
      Nat.findGreatest_spec (hQbound j0 hj0) hj0
    obtain ⟨γ, hγd, hγ⟩ := hJ
    refine ⟨Nat.find hP, _, γ, ?_, hγd, hγ, hmin, fun j hj β hβ => ?_⟩
    · by_contra h
      exact hγ (cT_of_not h _)
    · by_contra h
      have hQ : Q j := ⟨β, hβ, h⟩
      exact absurd (Nat.le_findGreatest (hQbound j hQ) hQ) (not_le.mpr hj)
  refine mem_nonZeroDivisors_iff.mpr ⟨fun b hab => ?_, fun b hba => ?_⟩
  · by_contra hb
    obtain ⟨d, J, γ, hγ, hγd, hγne, hmin, hmax⟩ := low b hb
    set γ' := γ.mapDomain (· + (K : ℤ)) with hγ'def
    have hγ' : ProgFree γ' := hγ.shift _
    have hlow : ∀ j, ∀ β : ℤ →₀ ℕ, β.degree < γ'.degree →
        cT β ((⇑(SkewPolynomial.φ : R_158 →+* R_158))^[K] (b.coeff j)) = 0 := by
      intro j β hβ
      rw [cT_phi_iterate]
      exact hmin j _ (by rw [degree_shift]; rw [hγ'def, degree_shift] at hβ; omega)
    have key := congrArg (fun p => cT γ' (SkewPolynomial.coeff p (K + J))) hab
    simp only [SkewPolynomial.coeff_zero, cT_zero] at key
    rw [DartLean.SkewPolynomial.coeff_mul, cT_sum, Finset.sum_eq_single (K, J)] at key
    · rw [cT_mul_of_low_right hγ' _ _ (hlow J), cT_phi_iterate, hγ'def, mapDomain_shift_shift,
        add_neg_cancel, mapDomain_shift_zero, cT_zero_eq] at key
      exact mul_ne_zero haK hγne key
    · rintro ⟨k, j⟩ hkj hne
      rw [Finset.mem_antidiagonal] at hkj
      simp only at hkj hne ⊢
      rcases lt_trichotomy k K with h | h | h
      · rw [cT_mul_of_low_right hγ' _ _ ?_, cT_phi_iterate, hγ'def, mapDomain_shift_shift,
          hmax j (by omega) _ (by rw [degree_shift]; exact hγd), mul_zero]
        intro β hβ
        rw [cT_phi_iterate]
        exact hmin j _ (by rw [degree_shift]; rw [hγ'def, degree_shift] at hβ; omega)
      · exact absurd (by rw [h, show j = J by omega]) hne
      · rw [cT_mul_of_low_right hγ' _ _ ?_, cT_zero_eq, haK' k h, zero_mul]
        intro β hβ
        rw [cT_phi_iterate]
        exact hmin j _ (by rw [degree_shift]; rw [hγ'def, degree_shift] at hβ; omega)
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : K + J = K + J)) h
  · by_contra hb
    obtain ⟨d, J, γ, hγ, hγd, hγne, hmin, hmax⟩ := low b hb
    have key := congrArg (fun p => cT γ (SkewPolynomial.coeff p (J + K))) hba
    simp only [SkewPolynomial.coeff_zero, cT_zero] at key
    rw [DartLean.SkewPolynomial.coeff_mul, cT_sum, Finset.sum_eq_single (J, K)] at key
    · rw [cT_mul_of_low_left hγ _ _ (fun β hβ => hmin J β (hγd ▸ hβ)), cT_zero_phi_iterate,
        cT_zero_eq] at key
      exact mul_ne_zero hγne haK key
    · rintro ⟨j, k⟩ hjk hne
      rw [Finset.mem_antidiagonal] at hjk
      simp only at hjk hne ⊢
      rw [cT_mul_of_low_left hγ _ _ (fun β hβ => hmin j β (hγd ▸ hβ)), cT_zero_phi_iterate,
        cT_zero_eq]
      rcases lt_trichotomy j J with h | h | h
      · rw [haK' k (by omega), mul_zero]
      · exact absurd (by rw [h, show k = K by omega]) hne
      · rw [hmax j h γ hγd, zero_mul]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : J + K = J + K)) h

/-- An element killed by the augmentation is annihilated on the left by a nonzero constant
`C(x^W)`. -/
theorem exists_C_mul_eq_zero {a : SkewPolynomial R_158} (ha : aug a = 0) :
    ∃ s : R_158, s ≠ 0 ∧ SkewPolynomial.C s * a = 0 := by
  classical
  have hq := aug_eq_zero_iff.mp ha
  choose f hf using fun q => R_158.mk_surjective (SkewPolynomial.coeff a q)
  obtain ⟨W, hW, hWj⟩ := exists_witness ((Finset.range (DartLean.SkewPolynomial.natDegree a + 1)).sup
    fun q => (f q).vars.sup Int.natAbs)
  refine ⟨monoT (indW W), monoT_ne_zero (progFree_indW hW), ?_⟩
  refine DartLean.SkewPolynomial.eq_zero_of_forall_coeff_eq_zero fun q => ?_
  rw [R_148.coeff_C_mul]
  by_cases hqN : q ≤ DartLean.SkewPolynomial.natDegree a
  · rw [← hf q, mul_comm]
    refine mk_mul_monoT_indW_eq_zero ?_ fun p hp => hWj p ?_
    · rw [← constantCoeffQuot_mk, hf q]
      exact hq q
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast (Finset.le_sup (f := Int.natAbs) hp).trans
        (Finset.le_sup (f := fun q => (f q).vars.sup Int.natAbs)
          (Finset.mem_range.mpr (by omega)))
  · rw [DartLean.SkewPolynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

end R_148

/-- **`SUBSET_000009` (zero divisors) of `R_148 = T[Y; σ]`**: exactly the kernel of the
augmentation `aug : R_148 → ℚ[Y]`, i.e. the skew polynomials all of whose coefficients have zero
constant term. -/
theorem R_148_mem_zeroDivisors_iff (a : R_148) :
    a ∈ zeroDivisors R_148 ↔ R_148.aug a = 0 := by
  constructor
  · intro ha
    by_contra h
    exact ha (R_148.mem_nonZeroDivisors_of_aug_ne_zero h)
  · intro ha hreg
    obtain ⟨s, hs, hsa⟩ := R_148.exists_C_mul_eq_zero ha
    have h0 := (mem_nonZeroDivisors_iff.mp hreg).2 _ hsa
    have := congrArg (fun p : SkewPolynomial R_158 => SkewPolynomial.coeff p 0) h0
    simp only [R_148_coeff_C, SkewPolynomial.coeff_zero] at this
    exact hs this

/-- `zeroDivisors R_148` as a set (`R_148_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_148_zeroDivisors_eq :
    (zeroDivisors R_148 : Set R_148) = {a : R_148 | R_148.aug a = 0} :=
  Set.ext fun y => R_148_mem_zeroDivisors_iff (a := y)

end DartLean
