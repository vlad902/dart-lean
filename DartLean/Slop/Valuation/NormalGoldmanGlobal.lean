module

public import DartLean.Slop.Valuation.NormalGoldmanValuation
public import DartLean.Slop.Completion.AlmostMaximalDomain
public import DartLean.Slop.Distributive.Arithmetical
public import DartLean.Slop.Completion.LinearCompactExtension
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Defs

@[expose] public section

/-! # Almost maximal Goldman domains: localizations, semilocality, Prüfer

For an almost maximal domain `R` (every `R ⧸ I`, `I ≠ 0`, linearly compact) with a Goldman element
`u` (every nonzero `q` divides a power of `u`):
* `NormalGoldman.finite_setOf_isMaximal` — `R` has finitely many maximal ideals;
* `NormalGoldman.valuationRing_localization` — if `R` is integrally closed, every `R_M` is a
  valuation ring (`valuationRing_of_hasFiniteUniformDimension` applied to `R_M`, `a = u`);
* `NormalGoldman.distrib_of_almostMaximal_goldman` — hence the ideal lattice of `R` is
  distributive (`R` is arithmetical, i.e. Prüfer).
-/

namespace DartLean

namespace NormalGoldman

universe u

/-- The Goldman condition `K = A[1/a]` in divisibility form gives the fraction form. -/
theorem goldman_of_dvd {A : Type*} [CommRing A] [IsDomain A] {K : Type*} [Field K] [Algebra A K]
    [IsFractionRing A K] (a : A) (hdvd : ∀ q : A, q ≠ 0 → ∃ n : ℕ, q ∣ a ^ n) (x : K) :
    ∃ n : ℕ, ∃ r : A, algebraMap A K r = algebraMap A K a ^ n * x := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  obtain ⟨n, c, hc⟩ := hdvd q (nonZeroDivisors.ne_zero hq)
  have hq0 : algebraMap A K q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (nonZeroDivisors.ne_zero hq)
  refine ⟨n, p * c, ?_⟩
  rw [← map_pow, hc, map_mul, map_mul]
  field_simp

/-- `P_145` in divisibility form. -/
theorem dvd_pow_of_isLocalization_away {R : Type u} [CommRing R] [IsDomain R] {v : R}
    (hloc : IsLocalization.Away v (FractionRing R)) (q : R) (hq : q ≠ 0) :
    ∃ n : ℕ, q ∣ v ^ n := by
  have hq' : algebraMap R (FractionRing R) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hq
  obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hr⟩ :=
    IsLocalization.surj (Submonoid.powers v) (algebraMap R (FractionRing R) q)⁻¹
  refine ⟨n, r, IsFractionRing.injective R (FractionRing R) ?_⟩
  simp only at hr
  rw [map_mul, ← hr, ← mul_assoc, mul_inv_cancel₀ hq', one_mul]

variable {R : Type u} [CommRing R]

/-- **An almost maximal Goldman domain has finitely many maximal ideals**: every nonzero maximal
ideal contains the Goldman element `v`, and `R ⧸ vR` is linearly compact. -/
theorem finite_setOf_isMaximal [IsDomain R]
    (hq : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I)) {v : R} (hv : v ≠ 0)
    (hdvd : ∀ q : R, q ≠ 0 → ∃ n : ℕ, q ∣ v ^ n) : {M : Ideal R | M.IsMaximal}.Finite := by
  have hspan : Ideal.span {v} ≠ ⊥ := by simpa using hv
  have hfin := finite_setOf_isMaximal_ge_of_quotient (Ideal.span {v})
    (finite_setOf_isMaximal_of_isLinearlyCompact (hq _ hspan))
  refine (hfin.union (Set.finite_singleton (⊥ : Ideal R))).subset fun M hM => ?_
  by_cases hM0 : M = ⊥
  · exact Or.inr hM0
  · left
    obtain ⟨q, hqM, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
    obtain ⟨n, hn⟩ := hdvd q hq0
    have hM' : M.IsMaximal := hM
    refine ⟨hM', (Ideal.span_singleton_le_iff_mem _).mpr ?_⟩
    exact hM'.isPrime.mem_of_pow_mem n (Ideal.mem_of_dvd _ hn hqM)

/-- In an integrally closed almost maximal Goldman domain every
`R_M` is a valuation ring. -/
theorem valuationRing_localization [IsDomain R] [IsIntegrallyClosed R]
    (hq : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I)) {v : R} (hv : v ≠ 0)
    (hdvd : ∀ q : R, q ≠ 0 → ∃ n : ℕ, q ∣ v ^ n) (M : Ideal R) [hM : M.IsMaximal] :
    ValuationRing (Localization.AtPrime M) := by
  set Rm := Localization.AtPrime M
  have hhl := isHLocal_of_isLinearlyCompact_quotient hq
  have hloc := isLinearlyCompact_localization_quotient hhl hq M hM
  have : IsIntegrallyClosed Rm :=
    isIntegrallyClosed_of_isLocalization Rm M.primeCompl M.primeCompl_le_nonZeroDivisors
  set a : Rm := algebraMap R Rm v
  have hinj : Function.Injective (algebraMap R Rm) :=
    IsLocalization.injective Rm M.primeCompl_le_nonZeroDivisors
  have ha : a ≠ 0 := (map_ne_zero_iff _ hinj).mpr hv
  have hdvd' : ∀ q : Rm, q ≠ 0 → ∃ n : ℕ, q ∣ a ^ n := by
    intro q hq0
    obtain ⟨⟨q₀, s⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl q
    have hq₀ : q₀ ≠ 0 := by rintro rfl; exact hq0 (by simp)
    obtain ⟨n, c, hc⟩ := hdvd q₀ hq₀
    refine ⟨n, algebraMap R Rm c * algebraMap R Rm s, ?_⟩
    have hspec := IsLocalization.mk'_spec Rm q₀ s
    simp only
    rw [← map_pow, hc, map_mul, ← hspec]
    ring
  have hspan : Ideal.span {a} ≠ ⊥ := by simpa using ha
  have hU : HasFiniteUniformDimension Rm (Rm ⧸ Ideal.span {a}) :=
    hasFiniteUniformDimension_of_isLinearlyCompact
      (isLinearlyCompact_of_surjective_algebraMap Ideal.Quotient.mk_surjective (hloc _ hspan))
  exact valuationRing_of_hasFiniteUniformDimension (K := FractionRing Rm) a ha
    (goldman_of_dvd a hdvd') hU

/-- **An integrally closed almost maximal Goldman domain is arithmetical** (its ideal lattice is
distributive, i.e. it is a Prüfer domain). -/
theorem distrib_of_almostMaximal_goldman [IsDomain R] [IsIntegrallyClosed R]
    (hq : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I)) {v : R} (hv : v ≠ 0)
    (hdvd : ∀ q : R, q ≠ 0 → ∃ n : ℕ, q ∣ v ^ n) (I J K : Ideal R) :
    I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K := by
  refine (distrib_iff_forall_localization_total R).mpr (fun M _ => ?_) I J K
  have := valuationRing_localization hq hv hdvd M
  exact fun I J => (ValuationRing.iff_ideal_total.mp this).total I J

end NormalGoldman

end DartLean
