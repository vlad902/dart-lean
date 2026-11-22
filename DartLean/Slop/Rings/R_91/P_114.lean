module

public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.Rings.R_91.Def
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000091 = ℝ[x, y]/(x² + y² − 1)` is not a UFD (`PROP_000114`, **lacks**)

DART's reason is *"divisor class group is the group of two elements"*.  No divisor-class-group
theory is needed: the failure is visible in the single relation

  `x² = (1 − y)(1 + y)`,

with `1 − y` and `1 + y` **comaximal** (their sum is `2`).  In a UFD a coprime factorization of a
square forces each factor to be a unit times a square
(`exists_associated_pow_of_mul_eq_pow`), so `1 − y = u · d²`.  That is impossible for
**degree-parity** reasons, once one knows the two structural facts about
`S = ℝ[y][x]/(x² + y² − 1)`:

* every element is uniquely `a + b·x` with `a, b ∈ ℝ[y]` (`R_91_rep`, `R_91_rep_zero`);
* the units of `S` are exactly the nonzero real constants (`R_91_isUnit`), which follows from
  the **norm** `N(a + bx) = a² + b²(y² − 1)`: over `ℝ` (a *formally real* field!) the two terms
  can never cancel, since their leading coefficients are `(lc a)²` and `(lc b)²`, both `≥ 0`.

Writing `d = p + q·x`, `d² = (p² − q²(y²−1)) + 2pq·x`, so `pq = 0`; then either `k p² = 1 − y`
(degree `2·deg p = 1`, absurd) or `−k q²(y²−1) = 1 − y` (degree `2·deg q + 2 = 1`, absurd). -/

/-- `S = (ℝ[y])[x] ⧸ (x² + y² − 1)`, the presentation of `R_91` as a quadratic extension of
`ℝ[y]`. -/
abbrev S_91 := AdjoinRoot g_91

/-- The structure map `ℝ[y] → S`. -/
noncomputable abbrev ι_91 : Polynomial ℝ →+* S_91 := AdjoinRoot.of g_91

/-- The class of `x` in `S`. -/
noncomputable abbrev α_91 : S_91 := AdjoinRoot.root g_91

instance S_91_isDomain : IsDomain S_91 := AdjoinRoot.isDomain_of_prime g_91_prime

/-- `R_91 ≅ (ℝ[y])[x] ⧸ (x² + y² − 1)`. -/
noncomputable def R_91_equivS : R_91 ≃+* S_91 :=
  Ideal.quotientEquiv I_91 (Ideal.span {g_91}) (mvPolyFinTwoEquiv ℝ) (by
    rw [I_91, Ideal.map_span]
    simp [mvPolyFinTwoEquiv_f_91])

/-! ## The quadratic structure -/

theorem g_91_degree : g_91.degree = 2 := by
  rw [Polynomial.degree_eq_natDegree g_91_monic.ne_zero, g_91_natDegree]
  rfl

theorem α_91_sq : α_91 ^ 2 = - ι_91 c_91 := by
  have h : Polynomial.eval₂ ι_91 α_91 (Polynomial.X ^ 2 + Polynomial.C c_91) = 0 :=
    AdjoinRoot.eval₂_root g_91
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  linear_combination h

/-- Every element of `S` is `a + b·x` for some `a, b ∈ ℝ[y]`. -/
theorem R_91_rep (z : S_91) : ∃ a b : Polynomial ℝ, z = ι_91 a + ι_91 b * α_91 := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    refine ⟨(p %ₘ g_91).coeff 0, (p %ₘ g_91).coeff 1, ?_⟩
    have hmk : AdjoinRoot.mk g_91 (p %ₘ g_91) = AdjoinRoot.mk g_91 p := by
      rw [AdjoinRoot.mk_eq_mk, Polynomial.modByMonic_eq_sub_mul_div p g_91]
      exact ⟨- (p /ₘ g_91), by ring⟩
    have hdeg : (p %ₘ g_91).degree ≤ 1 := by
      have h2 := Polynomial.degree_modByMonic_lt p g_91_monic
      rw [g_91_degree] at h2
      exact Order.le_of_lt_succ h2
    have heq := Polynomial.eq_X_add_C_of_degree_le_one hdeg
    rw [← hmk]
    conv_lhs => rw [heq]
    simp [AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    ring

/-- The representation `a + b·x` is unique. -/
theorem R_91_rep_zero {a b : Polynomial ℝ} (h : ι_91 a + ι_91 b * α_91 = 0) : a = 0 ∧ b = 0 := by
  have hmk : AdjoinRoot.mk g_91 (Polynomial.C b * Polynomial.X + Polynomial.C a) = 0 := by
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rw [← h]; ring
  have hdvd : g_91 ∣ (Polynomial.C b * Polynomial.X + Polynomial.C a) :=
    AdjoinRoot.mk_eq_zero.mp hmk
  have hzero : (Polynomial.C b * Polynomial.X + Polynomial.C a) = 0 := by
    by_contra hne
    have hd : (Polynomial.C b * Polynomial.X + Polynomial.C a).degree < g_91.degree := by
      refine lt_of_le_of_lt (Polynomial.degree_linear_le) ?_
      rw [g_91_degree]
      decide
    exact hne (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hd)
  constructor
  · have := congrArg (fun q => q.coeff 0) hzero
    simpa using this
  · have := congrArg (fun q => q.coeff 1) hzero
    simpa using this

theorem R_91_rep_unique {a b a' b' : Polynomial ℝ}
    (h : ι_91 a + ι_91 b * α_91 = ι_91 a' + ι_91 b' * α_91) : a = a' ∧ b = b' := by
  have h0 : ι_91 (a - a') + ι_91 (b - b') * α_91 = 0 := by
    rw [map_sub, map_sub]; linear_combination h
  obtain ⟨h1, h2⟩ := R_91_rep_zero h0
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

theorem R_91_mul_rep (a b a' b' : Polynomial ℝ) :
    (ι_91 a + ι_91 b * α_91) * (ι_91 a' + ι_91 b' * α_91)
      = ι_91 (a * a' - b * b' * c_91) + ι_91 (a * b' + a' * b) * α_91 := by
  have hα := α_91_sq
  simp only [map_sub, map_add, map_mul]
  linear_combination (ι_91 b * ι_91 b') * hα

/-! ## The norm -/

/-- `N(a + bx) = a² + b²(y² − 1)`. -/
noncomputable def nrm_91 (a b : Polynomial ℝ) : Polynomial ℝ := a ^ 2 + b ^ 2 * c_91

theorem nrm_91_mul (a b a' b' : Polynomial ℝ) :
    nrm_91 (a * a' - b * b' * c_91) (a * b' + a' * b) = nrm_91 a b * nrm_91 a' b' := by
  simp only [nrm_91]; ring

theorem c_91_natDegree : c_91.natDegree = 2 := by
  rw [c_91]
  compute_degree!

theorem c_91_ne_zero : c_91 ≠ 0 := fun h ↦ by
  have := c_91_natDegree; rw [h] at this; simp at this

theorem c_91_leadingCoeff : c_91.leadingCoeff = 1 := by
  have : c_91.Monic := by rw [c_91]; monicity!
  exact this

/-- **The key non-cancellation.**  `a² + b²(y² − 1)` is a nonzero constant only if `b = 0`:
the leading coefficients of `a²` and of `b²(y² − 1)` are `(lc a)²` and `(lc b)²`, both squares in
the *formally real* field `ℝ`, so they cannot cancel. -/
theorem nrm_91_const {a b : Polynomial ℝ} {k : ℝ} (_hk : k ≠ 0)
    (h : nrm_91 a b = Polynomial.C k) : b = 0 := by
  by_contra hb
  set q : Polynomial ℝ := b ^ 2 * c_91 with hq
  have hqne : q ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb) c_91_ne_zero
  have hqdeg : q.natDegree = 2 * b.natDegree + 2 := by
    rw [hq, Polynomial.natDegree_mul (pow_ne_zero 2 hb) c_91_ne_zero,
      Polynomial.natDegree_pow, c_91_natDegree]
  have hqlc : q.leadingCoeff = (b.leadingCoeff) ^ 2 := by
    rw [hq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, c_91_leadingCoeff, mul_one]
  have hCk : (Polynomial.C k).degree < q.degree := by
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Polynomial.degree_eq_natDegree hqne, hqdeg]
    exact_mod_cast Nat.cast_lt.mpr (by omega : 0 < 2 * b.natDegree + 2)
  have ha : a ≠ 0 := by
    rintro rfl
    have hqk : q = Polynomial.C k := by
      rw [← h, nrm_91, hq]; ring
    rw [hqk] at hCk
    exact lt_irrefl _ hCk
  have hsq : a ^ 2 = Polynomial.C k + (-q) := by
    rw [← h, nrm_91, hq]; ring
  have hlc : (a.leadingCoeff) ^ 2 = - (b.leadingCoeff) ^ 2 := by
    have h1 : (a ^ 2).leadingCoeff = (Polynomial.C k + (-q)).leadingCoeff := by rw [hsq]
    rw [Polynomial.leadingCoeff_pow] at h1
    rw [Polynomial.leadingCoeff_add_of_degree_lt (by rwa [Polynomial.degree_neg])] at h1
    rw [h1, Polynomial.leadingCoeff_neg, hqlc]
  have hb' : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb
  have hpos : 0 < b.leadingCoeff ^ 2 := by positivity
  linarith [sq_nonneg a.leadingCoeff]

/-! ## Units of `S` -/

theorem R_91_isUnit {a b : Polynomial ℝ} (h : IsUnit (ι_91 a + ι_91 b * α_91)) :
    ∃ k : ℝ, k ≠ 0 ∧ ι_91 a + ι_91 b * α_91 = ι_91 (Polynomial.C k) := by
  obtain ⟨v, hv⟩ := h.exists_right_inv
  obtain ⟨a', b', rfl⟩ := R_91_rep v
  rw [R_91_mul_rep] at hv
  have hone : (1 : S_91) = ι_91 1 + ι_91 0 * α_91 := by simp
  rw [hone] at hv
  obtain ⟨h1, h2⟩ := R_91_rep_unique hv
  have hn : nrm_91 a b * nrm_91 a' b' = 1 := by
    rw [← nrm_91_mul, h1, h2]
    simp [nrm_91]
  have hunit : IsUnit (nrm_91 a b) := IsUnit.of_mul_eq_one _ hn
  obtain ⟨k, hkunit, hk⟩ := Polynomial.isUnit_iff.mp hunit
  have hkne : k ≠ 0 := hkunit.ne_zero
  have hb : b = 0 := nrm_91_const hkne hk.symm
  subst hb
  have ha2 : a ^ 2 = Polynomial.C k := by rw [hk, nrm_91]; ring
  have hane : a ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at ha2
    exact hkne (by simpa using (Polynomial.C_eq_zero.mp ha2.symm))
  have hdeg : a.natDegree = 0 := by
    have := congrArg Polynomial.natDegree ha2
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_C] at this
    omega
  obtain ⟨r, hr⟩ := Polynomial.natDegree_eq_zero.mp hdeg
  refine ⟨r, ?_, ?_⟩
  · rintro rfl
    exact hane (by rw [← hr]; simp)
  · rw [hr]; simp

/-! ## `x² = (1 − y)(1 + y)` and the failure of unique factorization -/

/-- `1 − y`. -/
noncomputable def um_91 : Polynomial ℝ := 1 - Polynomial.X

/-- `1 + y`. -/
noncomputable def up_91 : Polynomial ℝ := 1 + Polynomial.X

theorem um_mul_up : um_91 * up_91 = - c_91 := by
  rw [um_91, up_91, c_91]; ring

theorem alpha_sq_eq : α_91 ^ 2 = ι_91 um_91 * ι_91 up_91 := by
  rw [← map_mul, um_mul_up, map_neg, α_91_sq]

theorem isUnit_two_poly : IsUnit ((2 : Polynomial ℝ)) := by
  have h : IsUnit ((2 : ℝ)) := isUnit_iff_ne_zero.mpr two_ne_zero
  have h2 := h.map (Polynomial.C : ℝ →+* Polynomial ℝ)
  rwa [map_ofNat] at h2

theorem um_add_up : um_91 + up_91 = 2 := by rw [um_91, up_91]; ring

theorem um_91_natDegree : um_91.natDegree = 1 := by
  rw [um_91]; compute_degree!

theorem um_91_ne_zero : um_91 ≠ 0 := fun h ↦ by
  have := um_91_natDegree; rw [h] at this; simp at this

/-- **The core obstruction.**  `1 − y` is not a unit times a square in `S_91`: writing
`d = p + q·x`, `d² = (p² − q²(y²−1)) + 2pq·x`, so `pq = 0`, and then either `k p² = 1 − y`
(degree `2·deg p = 1`, absurd) or `−k q²(y²−1) = 1 − y` (degree `2·deg q + 2 = 1`, absurd).

Isolated from `not_uniqueFactorizationMonoid_S_91` because the same obstruction, pushed along
`constantCoeff`, refutes unique factorization in `S_91⟦T⟧` — and hence in `RING_000092`
(`DartLean/Slop/Rings/R_92/Properties.lean`). -/
theorem not_associated_sq_um_91 (d : S_91) : ¬ Associated (d ^ 2) (ι_91 um_91) := by
  rintro ⟨w, hw⟩
  obtain ⟨pp, qq, hdrep⟩ := R_91_rep d
  -- the unit `w` is a real constant
  obtain ⟨e, f, hwrep⟩ := R_91_rep (w : S_91)
  obtain ⟨k, hkne, hwk⟩ := R_91_isUnit (a := e) (b := f) (by rw [← hwrep]; exact w.isUnit)
  rw [← hwrep] at hwk
  -- expand `d² · w`
  have hsq : d ^ 2 = ι_91 (pp * pp - qq * qq * c_91) + ι_91 (pp * qq + pp * qq) * α_91 := by
    rw [sq, hdrep, R_91_mul_rep]
  have hfinal : ι_91 (Polynomial.C k * (pp * pp - qq * qq * c_91))
      + ι_91 (Polynomial.C k * (pp * qq + pp * qq)) * α_91
      = ι_91 um_91 + ι_91 0 * α_91 := by
    rw [map_zero, zero_mul, add_zero, ← hw, hsq, hwk]
    push_cast [map_mul]
    ring
  obtain ⟨h1, h2⟩ := R_91_rep_unique hfinal
  have hCk : (Polynomial.C k : Polynomial ℝ) ≠ 0 := fun hc ↦ hkne (by simpa using hc)
  have hpq : pp * qq = 0 := by
    have h2' : Polynomial.C k * (pp * qq + pp * qq) = 0 := h2
    have : (2 : Polynomial ℝ) * (pp * qq) = 0 := by
      apply mul_left_cancel₀ hCk
      rw [mul_zero]
      linear_combination h2'
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by simp)
    · exact h
  rcases mul_eq_zero.mp hpq with hp0 | hq0
  · -- `p = 0`: `−k q² (y²−1) = 1 − y`, degree `2·deg q + 2 = 1`
    subst hp0
    have h1' : - (Polynomial.C k * (qq ^ 2 * c_91)) = um_91 := by
      rw [← h1]; ring
    have hq : qq ≠ 0 := by
      rintro rfl
      rw [show ((0 : Polynomial ℝ) ^ 2 * c_91) = 0 by ring, mul_zero, neg_zero] at h1'
      exact um_91_ne_zero h1'.symm
    have hdeg := congrArg Polynomial.natDegree h1'
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul hCk
      (mul_ne_zero (pow_ne_zero 2 hq) c_91_ne_zero), Polynomial.natDegree_C,
      Polynomial.natDegree_mul (pow_ne_zero 2 hq) c_91_ne_zero, Polynomial.natDegree_pow,
      c_91_natDegree, um_91_natDegree] at hdeg
    omega
  · -- `q = 0`: `k p² = 1 − y`, degree `2·deg p = 1`
    subst hq0
    have h1' : Polynomial.C k * pp ^ 2 = um_91 := by rw [← h1]; ring
    have hp : pp ≠ 0 := by
      rintro rfl
      rw [show ((0 : Polynomial ℝ) ^ 2) = 0 by ring, mul_zero] at h1'
      exact um_91_ne_zero h1'.symm
    have hdeg := congrArg Polynomial.natDegree h1'
    rw [Polynomial.natDegree_mul hCk (pow_ne_zero 2 hp), Polynomial.natDegree_C,
      Polynomial.natDegree_pow, um_91_natDegree] at hdeg
    omega

/-- `2` is a unit of `S_91`. -/
theorem isUnit_two_S_91 : IsUnit (ι_91 2) := isUnit_two_poly.map ι_91

/-- **`RING_000091` is not a unique factorization domain.**  If it were, `x² = (1−y)(1+y)` with
`(1−y)`, `(1+y)` comaximal would make `1 − y` a unit times a square, which the norm forbids. -/
theorem not_uniqueFactorizationMonoid_S_91 : ¬ UniqueFactorizationMonoid S_91 := by
  intro hufm
  classical
  let _ : GCDMonoid S_91 := UniqueFactorizationMonoid.toGCDMonoid S_91
  -- `gcd (1−y) (1+y)` divides their sum `2`, a unit
  have hgcd : IsUnit (gcd (ι_91 um_91) (ι_91 up_91)) := by
    refine isUnit_of_dvd_unit ?_ isUnit_two_S_91
    have h1 := gcd_dvd_left (ι_91 um_91) (ι_91 up_91)
    have h2 := gcd_dvd_right (ι_91 um_91) (ι_91 up_91)
    have hsum : ι_91 um_91 + ι_91 up_91 = ι_91 2 := by rw [← map_add, um_add_up]
    rw [← hsum]
    exact dvd_add h1 h2
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow hgcd (k := 2) alpha_sq_eq.symm
  exact not_associated_sq_um_91 d hd

/-- DART records `RING_000091 × PROP_000114` ("unique factorization domain") as **lacks**. -/
@[dart_ring_property]
theorem not_P_114_R_91 : ¬ P_114 R_91 := by
  rintro h
  obtain ⟨hcomm, hdom, hufm⟩ := P_114.well_defined R_91_equivS h
  exact not_uniqueFactorizationMonoid_S_91 hufm

end DartLean
