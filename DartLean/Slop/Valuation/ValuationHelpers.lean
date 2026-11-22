module

public import DartLean.Slop.Excellence.NotJ2Constructions
public import DartLean.Slop.RingProperties.P_131.Def
public import DartLean.Slop.CommutativeAlgebra.GoldmanDVR

@[expose] public section

universe u

namespace DartLean

namespace ValuationHelpers

/-! # Goldman criteria for valuation domains

A valuation domain `V` is a Goldman domain (`PROP_000145`) as soon as its nonzero primes have a
smallest member (Kaplansky, *Commutative Rings*, §1-3).  Two DaRT-shaped consequences:

* `P_145_of_isCatenaryOrder` — a catenary valuation domain (`PROP_000131`, which includes the
  existence of a saturated chain from `(0)` to any prime) is Goldman: the first step of a
  saturated chain from `(0)` to a nonzero prime is the smallest nonzero prime.
* `P_145_of_regular_open` — a valuation domain whose regular locus contains a nonempty open set
  (J-0, `PROP_000142`) is Goldman: a basic open `D(f) ⊆ Reg` either misses every nonzero prime
  (then `f` lies in all of them) or contains a nonzero prime `P` with `V_P` a regular local ring,
  hence a Noetherian valuation domain, hence with exactly one nonzero prime — so `P` is the
  smallest nonzero prime.
-/

variable {R : Type u} [CommRing R] [IsDomain R]

/-- **Goldman criterion.**  A domain with a nonzero element lying in every nonzero prime is a
Goldman domain. -/
theorem P_145_of_forall_mem_prime (u : R) (hu : u ≠ 0)
    (h : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → u ∈ P) : P_145 R := by
  refine P_145_of_forall_dvd_pow u hu fun b hb => ?_
  have hmem : u ∈ (Ideal.span ({b} : Set R)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine Submodule.mem_sInf.mpr ?_
    rintro J ⟨hJle, hJp⟩
    have hbJ : b ∈ J := hJle (Ideal.mem_span_singleton_self b)
    exact h J hJp fun h0 => hb (by simpa [h0] using hbJ)
  obtain ⟨n, hn⟩ := hmem
  exact ⟨n, Ideal.mem_span_singleton.mp hn⟩

/-- In a valuation domain, a nonzero prime `P` below which there is no other nonzero prime is
the smallest nonzero prime, so the domain is Goldman. -/
theorem P_145_of_minimal_nonzero_prime [ValuationRing R] (P : Ideal R) (hP : P ≠ ⊥)
    (hmin : ∀ Q : Ideal R, Q.IsPrime → Q ≠ ⊥ → Q ≤ P → Q = P) : P_145 R := by
  obtain ⟨u, huP, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  refine P_145_of_forall_mem_prime u hu0 fun Q hQ hQ0 => ?_
  rcases (ValuationRing.iff_ideal_total.mp inferInstance).total P Q with h | h
  · exact h huP
  · exact hmin Q hQ hQ0 h ▸ huP

/-- **T_100580 core.**  A valuation domain whose prime spectrum is catenary in DaRT's sense
(`IsCatenaryOrder`, existence clause only) is a Goldman domain. -/
theorem P_145_of_isCatenaryOrder [ValuationRing R]
    (hcat : IsCatenaryOrder (PrimeSpectrum R)) : P_145 R := by
  by_cases hex : ∃ P : Ideal R, P.IsPrime ∧ P ≠ ⊥
  swap
  · push Not at hex
    exact P_145_of_forall_mem_prime 1 one_ne_zero fun P hP hP0 => absurd (hex P hP) hP0
  obtain ⟨P, hP, hP0⟩ := hex
  let p0 : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  let p : PrimeSpectrum R := ⟨P, hP⟩
  obtain ⟨s, hhead, hlast, hcov⟩ := hcat.1 p0 p (show (⊥ : Ideal R) ≤ P from bot_le)
  have hlen : 0 < s.length := by
    by_contra h0
    have h0' : s.length = 0 := by omega
    apply hP0
    have : s.head = s.last := by
      simp only [RelSeries.head, RelSeries.last]
      congr 1
      ext
      simp [h0']
    rw [hhead, hlast] at this
    exact (congrArg PrimeSpectrum.asIdeal this).symm
  have hc := hcov ⟨0, hlen⟩
  have h0 : s (Fin.castSucc ⟨0, hlen⟩) = p0 := by
    rw [← hhead]; rfl
  rw [h0] at hc
  set P1 := s (Fin.succ ⟨0, hlen⟩)
  have hP1 : P1.asIdeal ≠ ⊥ := fun h => hc.lt.ne' (PrimeSpectrum.ext h)
  refine P_145_of_minimal_nonzero_prime P1.asIdeal hP1 fun Q hQ hQ0 hQle => ?_
  by_contra hne
  refine hc.2 (c := ⟨Q, hQ⟩) ?_ ?_
  · exact lt_of_le_of_ne (show (⊥ : Ideal R) ≤ Q from bot_le)
      fun h => hQ0 (congrArg PrimeSpectrum.asIdeal h).symm
  · exact lt_of_le_of_ne (show Q ≤ P1.asIdeal from hQle)
      fun h => hne (congrArg PrimeSpectrum.asIdeal h)

/-- **T_100581 core.**  A valuation domain whose regular locus contains a nonempty open subset of
`Spec R` is a Goldman domain. -/
theorem P_145_of_regular_open [ValuationRing R] {U : Set (PrimeSpectrum R)} (hU : IsOpen U)
    (hne : U.Nonempty) (hsub : U ⊆ regularLocus R) : P_145 R := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨_, ⟨f, rfl⟩, hpf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hpf
  by_cases hall : ∀ Q : Ideal R, Q.IsPrime → Q ≠ ⊥ → f ∈ Q
  · exact P_145_of_forall_mem_prime f hf0 hall
  push Not at hall
  obtain ⟨P, hP, hP0, hfP⟩ := hall
  have := hP
  have hreg : IsRegularLocalRing (Localization.AtPrime P) :=
    hsub (hfU (show (⟨P, hP⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen f from hfP))
  refine P_145_of_minimal_nonzero_prime P hP0 fun Q hQ hQ0 hQP => ?_
  have : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have hval : ValuationRing (Localization.AtPrime P) := NotJ2.valuationRing_localization_atPrime P
  have h4 : IsIntegrallyClosed (Localization.AtPrime P) ∧ ∀ P' : Ideal (Localization.AtPrime P),
      P' ≠ ⊥ → P'.IsPrime → P' = IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
      (R := Localization.AtPrime P)).out 2 4).mp hval
  have hdisj : Disjoint (P.primeCompl : Set R) Q :=
    Set.disjoint_left.mpr fun x hx hxQ => hx (hQP hxQ)
  have hQm : (Q.map (algebraMap R (Localization.AtPrime P))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl _ Q hQ hdisj
  have hcomap : Ideal.comap (algebraMap R (Localization.AtPrime P))
      (Q.map (algebraMap R (Localization.AtPrime P))) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint P.primeCompl (Localization.AtPrime P) hQ hdisj
  have hQm0 : Q.map (algebraMap R (Localization.AtPrime P)) ≠ ⊥ := by
    intro h
    apply hQ0
    rw [← hcomap, h]
    exact Ideal.comap_bot_of_injective _
      (IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors)
  rw [← hcomap, h4.2 _ hQm0 hQm]
  exact Localization.AtPrime.under_maximalIdeal

end ValuationHelpers

end DartLean
