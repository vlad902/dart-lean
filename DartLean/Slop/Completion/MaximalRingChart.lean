module

public import DartLean.Slop.Completion.MaximalRingAntichain
public import DartLean.Slop.Completion.AlmostMaximalDomain
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

universe u v

namespace DartLean

/-! # Local charts and almost-integral elements of normal linearly compact domains

* `MaximalRing.mem_or_inv_mem_of_isLocalRing_adjoin` (*local chart lemma*): if `U` is an
  integrally closed local domain, `t` lies in its fraction field and the chart `U[t]` is a local
  ring, then `t ∈ U` or `t⁻¹ ∈ U`.  In the local ring `U[t]` one of `t`, `1 - t` is a unit.  If
  `t` is, `t⁻¹ ∈ U[t]` is integral over `U`.  If `1 - t` is, `s = (1 - t)⁻¹ ∈ U[1 - t]` is integral
  over `U`, so `s ∈ U`; then `t ∈ U` when `s` is a unit, and `t⁻¹ = s / (s - 1) ∈ U` otherwise.
* `MaximalRing.isLinearlyCompact_adjoin`: if `R` is linearly compact and `c ≠ 0` has
  `c tⁿ ∈ R` for all `n`, then `R[t] ≅ c R[t] ⊆ R` is linearly compact, hence (as a domain) local.
* `MaximalRing.mem_or_inv_mem_of_almostIntegral` (*Theorem AI*): in a normal linearly compact
  local domain an almost-integral element `t` has `t ∈ R` or `t⁻¹ ∈ R`.
* `MaximalRing.dvd_or_dvd_of_powInf_ne_bot` (*Corollary AI1*): if `⋂ₙ aⁿR ≠ 0` then `a` is
  comparable under divisibility with every element.
* `MaximalRing.isCic_of_powInf_eq_bot` (*Corollary AI2*): if `⋂ₙ aⁿR = 0` for every nonzero
  nonunit `a`, then `R` is completely integrally closed.

The local chart lemma above avoids the classical chart argument: instead of showing that the
closed fibre of `U[t]` is a polynomial ring (homogeneous independence, with a separate
finite-residue-field reduction), it uses only that a linearly compact domain is local
(D. Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. 75 (1953) 79–90, Theorem 2;
`isLocalRing_of_isLinearlyCompact`).  The step "`t⁻¹ ∈ U[t]` implies `t⁻¹` integral" is
Mathlib's `exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top`.
-/

namespace MaximalRing

open Polynomial IsLocalRing

section Chart

variable {U : Type u} [CommRing U] {K : Type v} [Field K] [Algebra U K]

/-- If `y⁻¹ ∈ U[y]` then `y⁻¹` is integral over `U`. -/
theorem isIntegral_inv_of_inv_mem_adjoin [Nontrivial U] {y : K} (hy : y ≠ 0)
    (h : y⁻¹ ∈ Algebra.adjoin U {y}) : IsIntegral U y⁻¹ := by
  let := invertibleOfNonzero hy
  have hu : IsUnit (⟨y, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin U {y}) :=
    IsUnit.of_mul_eq_one ⟨y⁻¹, h⟩ (Subtype.ext (by simp [hy]))
  have hspan : (⊥ : Ideal U).map (algebraMap U (Algebra.adjoin U {y})) ⊔
      Ideal.span {⟨y, Algebra.subset_adjoin rfl⟩} = ⊤ := by
    rw [Ideal.span_singleton_eq_top.mpr hu, sup_top_eq]
  obtain ⟨p, hp, hpy⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top y ⊥
    bot_ne_top hspan
  refine ⟨p, ?_, by simpa [Polynomial.aeval_def] using hpy⟩
  simpa [Polynomial.Monic, sub_eq_zero] using hp

variable [IsFractionRing U K] [IsIntegrallyClosed U]

/-- **Local chart lemma.**  Let `U` be an integrally closed local domain with fraction field `K`,
and `t ∈ K`.  If the chart `U[t]` is a local ring, then `t ∈ U` or `t⁻¹ ∈ U`. -/
theorem mem_or_inv_mem_of_isLocalRing_adjoin [IsLocalRing U] (t : K)
    [IsLocalRing (Algebra.adjoin U {t})] :
    (∃ r : U, algebraMap U K r = t) ∨ ∃ r : U, algebraMap U K r = t⁻¹ := by
  have hmem : ∀ x : K, x ≠ 0 → x⁻¹ ∈ Algebra.adjoin U {x} → ∃ r : U, algebraMap U K r = x⁻¹ :=
    fun x hx h => IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_inv_of_inv_mem_adjoin hx h)
  have hunit : ∀ z : Algebra.adjoin U {t}, IsUnit z → (z : K)⁻¹ ∈ Algebra.adjoin U {t} := by
    rintro z ⟨w, rfl⟩
    have h1 : (w.val : K) * (w.inv : K) = 1 := by
      rw [← Subalgebra.coe_mul, w.val_inv]; rfl
    rw [inv_eq_of_mul_eq_one_right h1]
    exact w.inv.property
  rcases isUnit_or_isUnit_one_sub_self (⟨t, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin U {t})
    with h | h
  · by_cases ht : t = 0
    · exact Or.inl ⟨0, by simp [ht]⟩
    · exact Or.inr (hmem t ht (hunit _ h))
  · have h' : (1 - t)⁻¹ ∈ Algebra.adjoin U {t} := hunit _ h
    by_cases h1t : 1 - t = 0
    · exact Or.inl ⟨1, by rw [map_one]; linear_combination h1t⟩
    have hadj : Algebra.adjoin U {t} ≤ Algebra.adjoin U {1 - t} := by
      refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
      have h2 : (1 : K) - (1 - t) ∈ Algebra.adjoin U {1 - t} :=
        sub_mem (one_mem _) (Algebra.subset_adjoin (Set.mem_singleton _))
      simpa using h2
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (isIntegral_inv_of_inv_mem_adjoin h1t (hadj h'))
    have hr0 : algebraMap U K r ≠ 0 := by rw [hr]; exact inv_ne_zero h1t
    rcases isUnit_or_isUnit_one_sub_self r with hu | hu
    · -- `(1 - t)⁻¹` is a unit of `U`, so `t ∈ U`.
      have hv : algebraMap U K hu.unit⁻¹.val * algebraMap U K r = 1 := by
        rw [← map_mul, ← map_one (algebraMap U K)]
        exact congrArg _ hu.unit.inv_mul
      have hr' : algebraMap U K r * (1 - t) = 1 := by rw [hr]; exact inv_mul_cancel₀ h1t
      refine Or.inl ⟨1 - hu.unit⁻¹.val, ?_⟩
      rw [map_sub, map_one]
      linear_combination (t - 1) * hv + algebraMap U K hu.unit⁻¹.val * hr'
    · -- `r = (1 - t)⁻¹ ∈ 𝔪`, so `t⁻¹ = r / (r - 1) ∈ U`.
      refine Or.inr ⟨-(r * hu.unit⁻¹.val), ?_⟩
      have hu' : algebraMap U K hu.unit⁻¹.val * (1 - algebraMap U K r) = 1 := by
        rw [← map_one (algebraMap U K), ← map_sub, ← map_mul]
        exact congrArg _ hu.unit.inv_val
      have hr' : algebraMap U K r * (1 - t) = 1 := by rw [hr]; exact inv_mul_cancel₀ h1t
      rw [map_neg, map_mul]
      refine eq_inv_of_mul_eq_one_left ?_
      linear_combination hu' + algebraMap U K hu.unit⁻¹.val * hr'

end Chart

section AlmostIntegral

variable {R : Type u} [CommRing R] [IsDomain R]

local notation "φ" => algebraMap R (FractionRing R)

/-- If `R` is linearly compact and `c ≠ 0` satisfies `c tⁿ ∈ R` for all `n`, then the chart
`R[t]` (inside the fraction field) is linearly compact as a module over itself. -/
theorem isLinearlyCompact_adjoin (hlc : IsLinearlyCompact R R) {t : FractionRing R} {c : R}
    (hc : c ≠ 0) (h : ∀ n : ℕ, ∃ r : R,
      algebraMap R (FractionRing R) r = algebraMap R (FractionRing R) c * t ^ n) :
    IsLinearlyCompact (Algebra.adjoin R {t}) (Algebra.adjoin R {t}) := by
  set A := Algebra.adjoin R {t}
  set c' := algebraMap R (FractionRing R) c
  have hc' : c' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hc
  -- Every element of `R[t]` becomes integral after multiplying by `c`.
  have hint : ∀ z ∈ A, ∃ r : R, algebraMap R (FractionRing R) r = c' * z := by
    intro z hz
    have hz' : z ∈ Subalgebra.toSubmodule A := hz
    rw [Algebra.adjoin_eq_span, Submonoid.closure_singleton_eq] at hz'
    clear hz
    induction hz' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      exact h n
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]; ring⟩
    | smul s x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨s * a, by rw [map_mul, ha, Algebra.smul_def]; ring⟩
  let f : R →ₗ[R] FractionRing R :=
    (LinearMap.mulRight R c'⁻¹).comp (Algebra.linearMap R (FractionRing R))
  let P : Submodule R R := (Subalgebra.toSubmodule A).comap f
  let g : P →ₗ[R] A :=
    { toFun := fun r => ⟨f r, r.property⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun s x => Subtype.ext (f.map_smul s x) }
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨r, hr⟩ := hint z z.property
    have hfr : f r = z := by
      simp only [f, LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply,
        LinearMap.mulRight_apply, hr]
      field_simp
    exact ⟨⟨r, show f r ∈ Subalgebra.toSubmodule A from hfr ▸ z.property⟩, Subtype.ext hfr⟩
  exact ((hlc.of_le P).of_surjective g hg).of_restrictScalars

variable [IsIntegrallyClosed R] [IsLocalRing R]

/-- In an integrally closed linearly compact local domain, an almost-integral
element `t` (some `c ≠ 0` has `c tⁿ ∈ R` for all `n`) satisfies `t ∈ R` or `t⁻¹ ∈ R`. -/
theorem mem_or_inv_mem_of_almostIntegral (hlc : IsLinearlyCompact R R) {t : FractionRing R}
    {c : R} (hc : c ≠ 0) (h : ∀ n : ℕ, ∃ r : R,
      algebraMap R (FractionRing R) r = algebraMap R (FractionRing R) c * t ^ n) :
    (∃ r : R, algebraMap R (FractionRing R) r = t) ∨
      ∃ r : R, algebraMap R (FractionRing R) r = t⁻¹ := by
  have : IsLocalRing (Algebra.adjoin R {t}) :=
    isLocalRing_of_isLinearlyCompact (isLinearlyCompact_adjoin hlc hc h)
  exact mem_or_inv_mem_of_isLocalRing_adjoin t

/-- In an integrally closed linearly compact local domain,
if `⋂ₙ aⁿR ≠ 0` then for every `b`, `a ∣ b` or `b ∣ a`. -/
theorem dvd_or_dvd_of_powInf_ne_bot (hlc : IsLinearlyCompact R R) {a : R}
    (ha : powInf a ≠ ⊥) (b : R) : a ∣ b ∨ b ∣ a := by
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  rw [mem_powInf] at hd
  have hd' : ∀ n, a ^ n ∣ d := fun n => Ideal.mem_span_singleton.mp (hd n)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hd0 (zero_dvd_iff.mp (by simpa using hd' 1))
  by_contra hab
  rw [not_or] at hab
  have hb0 : b ≠ 0 := by rintro rfl; exact hab.1 (dvd_zero a)
  have hinj := IsFractionRing.injective R (FractionRing R)
  have hφa : φ a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha0
  have hφb : φ b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb0
  have halm : ∀ n : ℕ, ∃ r : R, φ r = φ d * (φ b / φ a) ^ n := by
    intro n
    obtain ⟨e, he⟩ := hd' n
    refine ⟨e * b ^ n, ?_⟩
    rw [he, map_mul, map_mul, map_pow, map_pow, div_pow]
    field_simp
  rcases mem_or_inv_mem_of_almostIntegral hlc hd0 halm with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine hab.1 ⟨r, hinj ?_⟩
    rw [map_mul, hr]; field_simp
  · refine hab.2 ⟨r, hinj ?_⟩
    rw [map_mul, hr, inv_div]; field_simp

/-- The "complete integral closure" condition: every almost-integral element of the fraction
field lies in `R`. -/
def IsCic (R : Type u) [CommRing R] [IsDomain R] : Prop :=
  ∀ x : FractionRing R, (∃ c : R, c ≠ 0 ∧ ∀ n : ℕ, ∃ r : R,
      algebraMap R (FractionRing R) r = algebraMap R (FractionRing R) c * x ^ n) →
    ∃ r : R, algebraMap R (FractionRing R) r = x

/-- If `R` is not completely integrally closed, some nonzero nonunit `u` has `⋂ₙ uⁿR ≠ 0`. -/
theorem exists_powInf_ne_bot_of_not_isCic (hlc : IsLinearlyCompact R R) (h : ¬ IsCic R) :
    ∃ u : R, u ≠ 0 ∧ ¬ IsUnit u ∧ powInf u ≠ ⊥ := by
  simp only [IsCic, not_forall, not_exists] at h
  obtain ⟨x, ⟨c, hc, hx⟩, hnot⟩ := h
  have hinj := IsFractionRing.injective R (FractionRing R)
  obtain ⟨u, hu⟩ := (mem_or_inv_mem_of_almostIntegral hlc hc hx).resolve_left
    (fun ⟨r, hr⟩ => hnot r hr)
  have hx0 : x ≠ 0 := by rintro rfl; exact hnot 0 (by simp)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at hu
    exact inv_ne_zero hx0 hu.symm
  have hux : φ u * x = 1 := by rw [hu]; exact inv_mul_cancel₀ hx0
  refine ⟨u, hu0, fun hunit => hnot ↑hunit.unit⁻¹ ?_, ?_⟩
  · have : φ u * φ ↑hunit.unit⁻¹ = 1 := by
      rw [← map_mul, ← map_one φ]; exact congrArg φ hunit.unit.mul_inv
    calc φ ↑hunit.unit⁻¹ = (φ u * x) * φ ↑hunit.unit⁻¹ := by rw [hux, one_mul]
      _ = x * (φ u * φ ↑hunit.unit⁻¹) := by ring
      _ = x := by rw [this, mul_one]
  · refine (Submodule.ne_bot_iff _).mpr ⟨c, mem_powInf.mpr fun n => ?_, hc⟩
    obtain ⟨r, hr⟩ := hx n
    refine Ideal.mem_span_singleton.mpr ⟨r, hinj ?_⟩
    rw [map_mul, hr, map_pow]
    calc φ c = φ c * (φ u * x) ^ n := by rw [hux, one_pow, mul_one]
      _ = φ u ^ n * (φ c * x ^ n) := by ring

/-- An integrally closed linearly compact local domain in which
`⋂ₙ uⁿR = 0` for every nonzero nonunit `u` is completely integrally closed. -/
theorem isCic_of_powInf_eq_bot (hlc : IsLinearlyCompact R R)
    (hL : ∀ u : R, u ≠ 0 → ¬ IsUnit u → powInf u = ⊥) : IsCic R := by
  by_contra h
  obtain ⟨u, hu0, hu, hne⟩ := exists_powInf_ne_bot_of_not_isCic hlc h
  exact hne (hL u hu0 hu)

end AlmostIntegral

end MaximalRing

end DartLean
