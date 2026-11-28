module

public import DartLean.Slop.RingTheorems.T_101415.PrincipalMaximal
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-! # Denominator ideals in normal J-2 domains -/

namespace DartLean.J2Krull

open IsLocalRing

universe u

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]

/-- The ideal of denominators of the fraction (z) over (R). -/
def denominator (z : K) : Ideal R where
  carrier := {x | z * algebraMap R K x ∈ (algebraMap R K).range}
  zero_mem' := by exact ⟨0, by simp⟩
  add_mem' {x y} hx hy := by
    change z * algebraMap R K (x + y) ∈ (algebraMap R K).range
    rw [map_add, mul_add]
    exact (algebraMap R K).range.add_mem hx hy
  smul_mem' a x hx := by
    change z * algebraMap R K (a * x) ∈ (algebraMap R K).range
    rw [map_mul, mul_left_comm]
    exact (algebraMap R K).range.mul_mem ⟨a, rfl⟩ hx

theorem mem_denominator {z : K} {x : R} :
    x ∈ denominator z ↔ z * algebraMap R K x ∈ (algebraMap R K).range := Iff.rfl

variable [IsFractionRing R K] [IsIntegrallyClosed R]

private theorem exists_excluding {z : K} (hz : z ∉ (algebraMap R K).range) :
    ∃ V : ValuationSubring K, (algebraMap R K).range ≤ V.toSubring ∧ z ∉ V := by
  let A := (algebraMap R K).range
  let f : R →+* A := (algebraMap R K).rangeRestrict
  let : Algebra R A := f.toAlgebra
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsIntegral R A :=
    ⟨fun y => by
      obtain ⟨x, rfl⟩ := (algebraMap R K).rangeRestrict_surjective y
      exact isIntegral_algebraMap⟩
  have : IsIntegrallyClosedIn A K := Subring.isIntegrallyClosedIn_iff.mpr fun _ hx => by
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (isIntegral_trans (R := R) _ hx)
    exact ⟨r, hr⟩
  exact Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := A) hz

variable [IsLocalRing R]

/-- When the denominator ideal has radical (mathfrak m), a power of (mathfrak m) is
contained in it. For every valuation excluding (z), its threshold is (v(z)^{-1}). -/
theorem exists_pow_le_denominator (hJ : IsJ2 R) {z : K}
    (hz : z ∉ (algebraMap R K).range)
    (hrad : maximalIdeal R ≤ (denominator z : Ideal R).radical) :
    ∃ n : ℕ, maximalIdeal R ^ n ≤ denominator z := by
  let ι := {V : ValuationSubring K // (algebraMap R K).range ≤ V.toSubring ∧ z ∉ V}
  have : Nonempty ι := by
    obtain ⟨V, hV⟩ := exists_excluding hz
    exact ⟨⟨V, hV⟩⟩
  let V : ι → ValuationSubring K := Subtype.val
  let c : (i : ι) → (V i).ValueGroup := fun i => ((V i).valuation z)⁻¹
  have hc (i : ι) : c i < 1 :=
    inv_lt_one_of_one_lt₀ (lt_of_not_ge (fun h =>
      i.property.2 (((V i).valuation_le_one_iff z).mp h)))
  have hv (i : ι) (x : R) : algebraMap R K x ∈ V i := i.property.1 ⟨x, rfl⟩
  obtain ⟨n, -, hn⟩ := exists_pow_le_cut V hv c hJ hc fun x hx => by
    obtain ⟨k, hk⟩ := hrad hx
    refine ⟨k, fun i => ?_⟩
    have h := ((V i).valuation_le_one_iff _).mpr (i.property.1 (mem_denominator.mp hk))
    rw [map_mul, map_pow, map_pow] at h
    change (V i).valuation (algebraMap R K x) ^ k ≤ ((V i).valuation z)⁻¹
    have hvz : 0 < (V i).valuation z :=
      zero_lt_one.trans (lt_of_not_ge fun h => i.property.2 (((V i).valuation_le_one_iff z).mp h))
    calc (V i).valuation (algebraMap R K x) ^ k
      _ = ((V i).valuation z)⁻¹ *
          ((V i).valuation z * (V i).valuation (algebraMap R K x) ^ k) := by
        rw [← mul_assoc, inv_mul_cancel₀ hvz.ne', one_mul]
      _ ≤ ((V i).valuation z)⁻¹ * 1 := mul_le_mul_of_nonneg_left h zero_le
      _ = _ := mul_one _
  refine ⟨n, fun x hx => ?_⟩
  by_contra h
  obtain ⟨W, hW, hxW⟩ := exists_excluding (show z * algebraMap R K x ∉
    (algebraMap R K).range from h)
  have hzW : z ∉ W := fun hz' => hxW (W.toSubring.mul_mem hz' (hW ⟨x, rfl⟩))
  have hb := hn x hx ⟨W, hW, hzW⟩
  change W.valuation (algebraMap R K x) ≤ (W.valuation z)⁻¹ at hb
  have hVz : 0 < W.valuation z :=
    zero_lt_one.trans (lt_of_not_ge fun h => hzW ((W.valuation_le_one_iff _).mp h))
  exact hxW ((W.valuation_le_one_iff _).mp (by
    rw [map_mul]
    calc W.valuation z * W.valuation (algebraMap R K x)
      _ ≤ W.valuation z * (W.valuation z)⁻¹ := mul_le_mul_of_nonneg_left hb zero_le
      _ = 1 := mul_inv_cancel₀ hVz.ne'))

omit [IsLocalRing R] in
private theorem span_inv_ne_top {z : K} (hz : z ∉ (algebraMap R K).range)
    (S : Subalgebra R K) (ht : z⁻¹ ∈ S) (hS : S ≤ Algebra.adjoin R {z⁻¹}) :
    Ideal.span {(⟨z⁻¹, ht⟩ : S)} ≠ ⊤ := by
  intro h
  have hz0 : z ≠ 0 := fun h => hz ⟨0, by simp [h]⟩
  obtain ⟨V, hV, hzV⟩ := exists_excluding hz
  have htV : z⁻¹ ∈ V := by
    rw [← V.valuation_le_one_iff, V.valuation.map_inv]
    exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge fun h => hzV
      ((V.valuation_le_one_iff _).mp h))).le
  let W : Subalgebra R K := { V.toSubring with algebraMap_mem' := fun x => hV ⟨x, rfl⟩ }
  have hSV : S ≤ W := hS.trans (Algebra.adjoin_le (Set.singleton_subset_iff.mpr htV))
  have h1 : (1 : S) ∈ Ideal.span {(⟨z⁻¹, ht⟩ : S)} := (Ideal.eq_top_iff_one _).mp h
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp h1
  have hw' : (w : K) * z⁻¹ = 1 := congrArg Subtype.val hw
  have hwz : (w : K) = z := by calc
    (w : K) = ((w : K) * z⁻¹) * z := by rw [mul_assoc, inv_mul_cancel₀ hz0, mul_one]
    _ = z := by rw [hw', one_mul]
  exact hzV (hwz ▸ hSV w.property)

/-- A fraction outside (R) cannot preserve the maximal ideal of a normal local J-2 domain
with nonzero maximal ideal. Adjoining its inverse would give a principal-maximal J-2 local
domain in which every member of the original maximal ideal is divisible by every power of
that inverse. -/
theorem not_stabilizes_maximalIdeal (hJ : IsJ2 R) (h𝔪 : maximalIdeal R ≠ ⊥)
    {z : K} (hz : z ∉ (algebraMap R K).range) :
    ¬ ∀ x ∈ maximalIdeal R, ∃ y ∈ maximalIdeal R, z * algebraMap R K x = algebraMap R K y := by
  classical
  intro h
  let S := Algebra.adjoin R ({z⁻¹} : Set K)
  let t : S := ⟨z⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let I : Ideal S := Ideal.span {t}
  have hz0 : z ≠ 0 := fun h => hz ⟨0, by simp [h]⟩
  have ht0 : t ≠ 0 := fun h => inv_ne_zero hz0 (congrArg Subtype.val h)
  obtain ⟨Q, hQ, hIQ⟩ := I.exists_le_maximal (span_inv_ne_top hz S t.property le_rfl)
  have hm (n : ℕ) (x : R) (hx : x ∈ maximalIdeal R) : t ^ n ∣ algebraMap R S x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      obtain ⟨y, hy, hxy⟩ := h x hx
      have htxy : algebraMap R S x = t * algebraMap R S y := by
        apply Subtype.ext
        change algebraMap R K x = z⁻¹ * algebraMap R K y
        rw [← hxy, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
      rw [htxy, pow_succ']
      exact mul_dvd_mul_left t (ih y hy)
  have hQI : Q ≤ I := by
    intro x hx
    obtain ⟨p, hp⟩ : ∃ p : Polynomial R, Polynomial.aeval z⁻¹ p = (x : K) := by
      have h := x.property
      change (x : K) ∈ Algebra.adjoin R {z⁻¹} at h
      rw [Algebra.adjoin_singleton_eq_range_aeval] at h
      exact h
    have hpx : Polynomial.aeval t p = x := by
      apply Subtype.ext
      change S.val (Polynomial.aeval t p) = (x : K)
      rw [← Polynomial.aeval_algHom_apply S.val t p]
      exact hp
    have hd : t ∣ x - algebraMap R S (p.coeff 0) := by
      have hd := map_dvd (Polynomial.aeval t : Polynomial R →ₐ[R] S)
        (Polynomial.X_dvd_sub_C (p := p))
      simpa only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hpx] using hd
    have hdiff : x - algebraMap R S (p.coeff 0) ∈ I := Ideal.mem_span_singleton.mpr hd
    have hrQ : algebraMap R S (p.coeff 0) ∈ Q := by
      simpa using Q.sub_mem hx (hIQ hdiff)
    have hr : p.coeff 0 ∈ maximalIdeal R := (mem_maximalIdeal _).mpr fun hu =>
      hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hrQ (hu.map _))
    have hrI : algebraMap R S (p.coeff 0) ∈ I := Ideal.mem_span_singleton.mpr (by
      simpa using hm 1 _ hr)
    simpa using I.add_mem hdiff hrI
  have hI : I.IsMaximal := (le_antisymm hIQ hQI).symm ▸ hQ
  let B := Localization.AtPrime I
  let g := algebraMap S B
  have hJS : IsJ2 S := hJ.of_finiteType (Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _))
  have hJB : IsJ2 B := hJS.of_isLocalization I.primeCompl B
  have hmax : maximalIdeal B = Ideal.span {g t} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I B]
    change (Ideal.span {t}).map g = Ideal.span {g t}
    rw [Ideal.map_span, Set.image_singleton]
  have hginj : Function.Injective g := IsLocalization.injective B I.primeCompl_le_nonZeroDivisors
  have hgt0 : g t ≠ 0 := (map_eq_zero_iff g hginj).not.mpr ht0
  have hB : IsDiscreteValuationRing B := isDiscreteValuationRing_of_maximalIdeal_eq_span hJB hmax
    (fun h => hgt0 (Ideal.span_singleton_eq_bot.mp (hmax.symm.trans h)))
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔪
  have haS : algebraMap R S a ≠ 0 := fun h =>
    ha0 ((map_eq_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mp
      (congrArg Subtype.val h))
  have haB : g (algebraMap R S a) ≠ 0 := (map_eq_zero_iff g hginj).not.mpr haS
  have hgt : ¬ IsUnit (g t) := (mem_maximalIdeal _).mp
    (hmax.symm ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible haB hϖ
  have hϖt : ϖ ∣ g t := Ideal.mem_span_singleton.mp
    (hϖ.maximalIdeal_eq ▸ (mem_maximalIdeal _).mpr hgt)
  have hd := (pow_dvd_pow_of_dvd hϖt (n + 1)).trans (by
    simpa only [map_pow] using map_dvd g (hm (n + 1) a ha))
  rw [hn] at hd
  have hd' := (Units.dvd_mul_left (u := u)).mp hd
  exact (Nat.not_succ_le_self n) ((pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp hd')

variable [IsDomain R]

/-- If the denominator of a missing fraction has radical the maximal ideal, the local
normal J-2 domain is a DVR. -/
theorem isDiscreteValuationRing_of_denominator (hJ : IsJ2 R) {z : K}
    (hz : z ∉ (algebraMap R K).range) (h𝔪 : maximalIdeal R ≠ ⊥)
    (hrad : maximalIdeal R ≤ (denominator z : Ideal R).radical) :
    IsDiscreteValuationRing R := by
  classical
  have hex := exists_pow_le_denominator hJ hz hrad
  have hd := Nat.find_spec hex
  have hd0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Ideal.one_eq_top] at hd
    apply hz
    simpa only [mem_denominator, map_one, mul_one] using hd (show (1 : R) ∈ ⊤ from trivial)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd0
  have hnot : ¬ maximalIdeal R ^ n ≤ denominator z := fun h =>
    (Nat.not_succ_le_self n) (hn ▸ Nat.find_min' hex h)
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp hnot
  let w := z * algebraMap R K y
  have hw : w ∉ (algebraMap R K).range := hy'
  have hwR (x : R) (hx : x ∈ maximalIdeal R) : w * algebraMap R K x ∈ (algebraMap R K).range := by
    rw [hn, pow_succ] at hd
    have hmem := hd (Ideal.mul_mem_mul hy hx)
    rw [mem_denominator, map_mul, ← mul_assoc] at hmem
    exact hmem
  have hnz := not_stabilizes_maximalIdeal hJ h𝔪 hw
  push Not at hnz
  obtain ⟨x, hx, h⟩ := hnz
  obtain ⟨r, hr⟩ := hwR x hx
  have hru : IsUnit r := (notMem_maximalIdeal).mp fun hrm => h r hrm hr.symm
  obtain ⟨u, rfl⟩ := hru
  refine isDiscreteValuationRing_of_maximalIdeal_eq_span hJ (le_antisymm ?_ (by
    rwa [Ideal.span_singleton_le_iff_mem])) h𝔪
  intro a ha
  obtain ⟨b, hb⟩ := hwR a ha
  refine Ideal.mem_span_singleton.mpr ⟨b * (↑u⁻¹ : R), ?_⟩
  apply IsFractionRing.injective R K
  let f := algebraMap R K
  calc f a = f a * (f (u : R) * f (↑u⁻¹ : R)) := by
        rw [← map_mul, Units.mul_inv, map_one, mul_one]
    _ = f x * ((w * f a) * f (↑u⁻¹ : R)) := by rw [hr]; ring
    _ = f (x * (b * (↑u⁻¹ : R))) := by rw [← hb, map_mul, map_mul]

end DartLean.J2Krull
