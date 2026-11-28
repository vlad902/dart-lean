module

public import DartLean.Slop.RingTheorems.T_101415.ValuationCuts
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

@[expose] public section

/-! # Principal maximal ideals in J-2 domains -/

namespace DartLean.J2Krull

open IsLocalRing

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]

/-- In a J-2 local domain a nonzero principal maximal ideal makes the ring a DVR.
The intersection of its powers is prime. If nonzero, its cotangent layer is nonzero and
divisible by the maximal ideal, with DVR quotient. This contradicts the J-2 chain obstruction. -/
theorem isDiscreteValuationRing_of_maximalIdeal_eq_span (hJ : IsJ2 R)
    {π : R} (hπ : maximalIdeal R = Ideal.span {π}) (h𝔪 : maximalIdeal R ≠ ⊥) :
    IsDiscreteValuationRing R := by
  classical
  have hπ0 : π ≠ 0 := fun h => h𝔪 (by rw [hπ, h, Ideal.span_singleton_eq_bot])
  let q : Ideal R := ⨅ n : ℕ, Ideal.span {π ^ n}
  have hq : q.IsPrime := NotJ2.isPrime_iInf_span_pow hπ
  have hqπ (n : ℕ) : q ≤ Ideal.span {π ^ n} := iInf_le _ n
  have hq𝔪 : q ≤ maximalIdeal R := by
    rw [hπ, ← pow_one π]
    exact hqπ 1
  have hπq : π ∉ q := by
    intro h
    have hdiv : π ^ 2 ∣ π := Ideal.mem_span_singleton.mp (hqπ 2 h)
    rw [pow_two, ← mul_one π] at hdiv
    have : π ∣ 1 := (mul_dvd_mul_iff_left hπ0).mp (by simpa only [mul_one] using hdiv)
    exact (mem_maximalIdeal π).mp (hπ.symm ▸ Ideal.mem_span_singleton_self π)
      (isUnit_of_dvd_one this)
  have hq0 : q = ⊥ := by
    by_contra hne
    let A := R ⧸ q
    let f := Ideal.Quotient.mk q
    have : IsLocalRing A := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
    have hmax : maximalIdeal A = Ideal.span {f π} := by
      have hm : ((maximalIdeal R).map f).IsMaximal :=
        Ideal.IsMaximal.map_of_surjective_of_ker_le (f := f)
          Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hq𝔪)
      rw [← eq_maximalIdeal hm, hπ, Ideal.map_span, Set.image_singleton]
    have hPIR : IsPrincipalIdealRing A :=
      NotJ2.isPrincipalIdealRing_of_maximalIdeal_eq_span hmax fun x hx => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hxq : x ∉ q := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mpr h)
        change x ∉ ⨅ n : ℕ, Ideal.span {π ^ n} at hxq
        rw [Submodule.mem_iInf] at hxq
        push Not at hxq
        obtain ⟨n, hn⟩ := hxq
        refine ⟨n, fun h => hn ?_⟩
        obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← map_pow, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hy
        have h1 := hqπ (n + 1) hy
        have h2 : y * π ^ (n + 1) ∈ Ideal.span {π ^ (n + 1)} :=
          Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
        have h3 := Ideal.sub_mem _ h2 h1
        rw [sub_sub_cancel] at h3
        exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π (Nat.le_succ n)) h3
    have hDVR : IsDiscreteValuationRing A := ⟨fun h =>
      hπq (Ideal.Quotient.eq_zero_iff_mem.mp (by
        have hm : f π ∈ maximalIdeal A := hmax.symm ▸ Ideal.mem_span_singleton_self _
        simpa only [h, Ideal.mem_bot] using hm))⟩
    have hdiv : q ≤ maximalIdeal R * q := by
      intro x hx
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (by simpa using hqπ 1 hx)
      have hyq : y ∈ q := by
        refine (Submodule.mem_iInf _).mpr fun n => Ideal.mem_span_singleton.mpr ?_
        have hd := Ideal.mem_span_singleton.mp (hqπ (n + 1) hx)
        rw [hy, pow_succ', mul_dvd_mul_iff_left hπ0] at hd
        exact hd
      rw [hy]
      exact Ideal.mul_mem_mul (hπ.symm ▸ Ideal.mem_span_singleton_self π) hyq
    have hrank : ¬ q ≤ q * q := by
      intro h
      let B := Localization.AtPrime q
      let g := algebraMap R B
      have hJ' : IsJ2 B := hJ.of_isLocalization q.primeCompl B
      have hq' : q.map g = maximalIdeal B := Localization.AtPrime.map_eq_maximalIdeal
      have hne' : maximalIdeal B ≠ ⊥ := by
        intro hm
        have hmap : q.map (algebraMap R B) = ⊥ := hq'.trans hm
        exact hne ((Ideal.map_eq_bot_iff_of_injective
          (IsLocalization.injective B q.primeCompl_le_nonZeroDivisors)).mp hmap)
      apply maximalIdeal_ne_sq hJ' hne'
      refine le_antisymm ?_ (Ideal.pow_le_self (by decide))
      rw [← hq', pow_two, ← Ideal.map_mul]
      exact Ideal.map_mono h
    exact J2LocalDomain.false_of_layer hJ q q le_rfl inferInstance hdiv hrank
  have hPIR : IsPrincipalIdealRing R :=
    NotJ2.isPrincipalIdealRing_of_maximalIdeal_eq_span hπ fun x hx => by
      by_contra! h
      have hxq : x ∈ q := (Submodule.mem_iInf _).mpr fun n => by
        rcases n with _ | n
        · rw [pow_zero, Ideal.span_singleton_one]
          exact Submodule.mem_top
        · exact h n
      exact hx (by simpa only [hq0, Ideal.mem_bot] using hxq)
  exact ⟨h𝔪⟩

end DartLean.J2Krull
