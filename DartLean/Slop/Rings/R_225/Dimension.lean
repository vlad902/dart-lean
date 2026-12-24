module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.MinimalPrimeChainTop
public import DartLean.Slop.Dimension.PrincipalIdealNotFlat
public import DartLean.Slop.Dimension.WeakGlobalDimLocalization
public import DartLean.Slop.Dimension.WeakGlobalDimSymmetric
public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_130.ContinuousMapWeakGlobalDim
public import DartLean.Slop.Rings.R_225.Properties

@[expose] public section

/-! # Dimensions of the ring of continuous germs

Every germ extends to a continuous function on `ℝ`, so `C(ℝ, ℝ) → R_225` is surjective; it is the
localization of `C(ℝ, ℝ)` at the maximal ideal of `0`. -/

namespace DartLean

open Filter Topology

namespace R_225

/-- The germ of a continuous function. -/
noncomputable def ofC : C(ℝ, ℝ) →+* R_225 where
  toFun f := mk f (.of_continuous f.continuous)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem ofC_surjective : Function.Surjective ofC := by
  intro a
  obtain ⟨f, hf, rfl⟩ := exists_eq_mk a
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hf
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hball
  have hle : -ε ≤ ε := by linarith
  have hc : ContinuousOn f (Set.Icc (-ε) ε) := fun x hx => (hball hx).continuousWithinAt
  refine ⟨⟨Set.IccExtend hle ((Set.Icc (-ε) ε).domRestrict f), hc.domRestrict.Icc_extend'⟩,
    (eq_iff rfl rfl).mpr ?_⟩
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hε) hε] with x hx
  exact Set.IccExtend_of_mem hle ((Set.Icc (-ε) ε).domRestrict f) hx

theorem hasFlatRoots : MinPrimeChain.HasFlatRoots R_225 := by
  intro a
  obtain ⟨f, rfl⟩ := ofC_surjective a
  let e : C(ℝ, ℝ) := ⟨expNegInvGlue, expNegInvGlue.contDiff (n := 0).continuous⟩
  refine ⟨ofC (e.comp (f * f)), fun y hy => ?_, fun n => ?_⟩
  · obtain ⟨y, rfl⟩ := ofC_surjective y
    refine (eq_zero_iff rfl).mpr (((eq_zero_iff rfl).mp hy).mono fun x hx => ?_)
    refine mul_eq_zero.mpr ((mul_eq_zero.mp hx).imp_left fun h => ?_)
    have : f x * f x ≤ 0 := expNegInvGlue.zero_iff_nonpos.mp h
    exact mul_self_eq_zero.mp (le_antisymm this (mul_self_nonneg _))
  · obtain ⟨u, hu⟩ := CXPrime.exists_expNegInvGlue_eq_pow_mul (n + 1)
    rw [← map_pow]
    refine map_dvd ofC ⟨f ^ (n + 1) * u.comp (f * f), ?_⟩
    ext x
    change expNegInvGlue (f x * f x) = f x ^ (n + 1) * (f x ^ (n + 1) * u (f x * f x))
    rw [hu, mul_pow, mul_assoc]

/-- The continuous functions not vanishing at `0`. -/
def S : Submonoid C(ℝ, ℝ) where
  carrier := {f | f 0 ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := mul_ne_zero

noncomputable instance : Algebra C(ℝ, ℝ) R_225 := ofC.toAlgebra

instance : IsLocalization S R_225 where
  map_units f := isUnit_of_eval_ne_zero f.property
  surj a := by
    obtain ⟨f, rfl⟩ := ofC_surjective a
    exact ⟨(f, 1), by simp [RingHom.algebraMap_toAlgebra]⟩
  exists_of_eq {f g} h := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ((eq_iff rfl rfl).mp h)
    refine ⟨⟨⟨fun x => max 0 (ε - |x|), by fun_prop⟩, ?_⟩, ?_⟩
    · change max 0 (ε - |(0 : ℝ)|) ≠ 0
      rw [abs_zero, sub_zero, max_eq_right hε.le]
      exact hε.ne'
    · ext x
      change max 0 (ε - |x|) * f x = max 0 (ε - |x|) * g x
      by_cases hx : |x| < ε
      · rw [show f x = g x from hball (by simpa [Real.dist_eq] using hx)]
      · rw [max_eq_left (by linarith), zero_mul, zero_mul]

end R_225

/-- A quotient of `C(ℝ, ℝ)` containing the constants. -/
@[dart_ring_fact]
theorem R_225_card_eq : Cardinal.mk R_225 = Cardinal.continuum := by
  refine le_antisymm ((Cardinal.mk_le_of_surjective R_225.ofC_surjective).trans
    (mk_continuousMap_le_continuum (X := ℝ) (Y := ℝ) (by rw [Cardinal.mk_real]))) ?_
  rw [← Cardinal.mk_real]
  exact Cardinal.mk_le_of_surjective (f := R_225.eval)
    fun c => ⟨R_225.ofC (ContinuousMap.const ℝ c), rfl⟩

/-- No prime covers a minimal prime, and `𝔪` is not a minimal prime. -/
@[dart_ring_fact]
theorem R_225_krullDim_eq : ringClassicalKrullDim R_225 = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have hred : IsReduced R_225 := P_10_R_225
  obtain ⟨P, hP, hPM⟩ :=
    Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ IsLocalRing.maximalIdeal R_225)
  refine MinPrimeChain.ringKrullDim_eq_top_of_minimalPrimes_lt R_225.hasFlatRoots hP
    inferInstance (lt_of_le_of_ne hPM fun h => ?_)
  obtain ⟨y, hyP, hy⟩ := CXPrime.exists_mul_eq_zero_of_mem_minimalPrimes hP
    (h ▸ R_225.X_mem_maximalIdeal)
  exact hyP (R_225.eq_zero_of_mul_X (mul_comm _ y ▸ hy) ▸ P.zero_mem)

/-- `w.gl.dim C(ℝ, ℝ) ≤ 2` passes to the localization, and a local ring with zero divisors has a
principal ideal that is not flat. -/
@[dart_ring_fact]
theorem R_225_weakGlobalDim_eq : weakGlobalDim R_225 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [← WeakGlobalDimSymm.weakGlobalDim_eq_of_ringEquiv
      (IsLocalization.algEquiv R_225.S (Localization R_225.S) R_225).toRingEquiv]
    exact weakGlobalDim_localization_le R_225.S (n := 2) (R_130.weakGlobalDim_le_two ℝ)
  · refine PrincipalNotFlat.two_le_weakGlobalDim_of_isLocalRing
      (x := R_225.ofSmooth (gmk _ R_155.Domain.gR_smoothNear0))
      (a := R_225.ofSmooth (gmk _ R_155.Domain.fR_smoothNear0)) ?_ ?_ ?_
    · rw [← map_mul, R_155.Domain.gmk_mul_eq_zero, map_zero]
    · exact (map_ne_zero_iff _ R_225.ofSmooth_injective).mpr R_155.Domain.gmk_fR_ne_zero
    · exact (map_ne_zero_iff _ R_225.ofSmooth_injective).mpr R_155.Domain.gmk_gR_ne_zero

end DartLean
