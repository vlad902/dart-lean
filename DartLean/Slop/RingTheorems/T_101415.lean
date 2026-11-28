module

public import DartLean.RingProperties.P_127.Def
public import DartLean.Slop.RingProperties.P_130.Def
public import DartLean.Slop.RingTheorems.T_101415.Denominator

@[expose] public section

/-! # A normal J-2 domain is a Krull domain

An excluded fraction has a height-one prime minimal over its denominator ideal. Locally the
J-2 chain obstruction gives a uniform bound on denominators, and adjoining an inverse turns a
fraction preserving the maximal ideal into an impossible infinitely divisible element of a DVR.
Thus a suitable multiple of the excluded fraction generates the maximal ideal by division.
Finite character comes from the finiteness of minimal primes of principal ideals.

Citation: this proof uses the J-2 chain obstruction and valuation power cuts. Standard
references on Krull domains and J-2 use a Noetherian hypothesis, and no published source for
this version is known. -/

namespace DartLean

open IsLocalRing

universe u

namespace J2Krull

variable {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]

private theorem dvr_at_minimalPrime_denominator (hJ : IsJ2 R) (z : FractionRing R)
    (P : Ideal R) [P.IsPrime] (hP : P ∈ (denominator z : Ideal R).minimalPrimes) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  let A := Localization.AtPrime P
  let K := FractionRing R
  let : Algebra A K := IsLocalization.localizationAlgebraOfSubmonoidLe A K P.primeCompl
    (nonZeroDivisors R) P.primeCompl_le_nonZeroDivisors
  have : IsScalarTower R A K := IsLocalization.localization_isScalarTower_of_submonoid_le A K
    P.primeCompl (nonZeroDivisors R) P.primeCompl_le_nonZeroDivisors
  have : IsFractionRing A K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl A K
  have : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A P.primeCompl
    P.primeCompl_le_nonZeroDivisors
  let I : Ideal R := denominator z
  let f := algebraMap R A
  let g := algebraMap A K
  have hfg (r : R) : g (f r) = algebraMap R K r := (IsScalarTower.algebraMap_apply R A K r).symm
  have hzA : z ∉ g.range := by
    rintro ⟨a, ha⟩
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj P.primeCompl a
    have hh := congrArg g hrs
    rw [map_mul, ha, hfg, hfg] at hh
    exact s.property (hP.1.2 (show (s : R) ∈ I from ⟨r, hh.symm⟩))
  have hI : I.map f ≤ (denominator z : Ideal A) := by
    rw [Ideal.map_le_iff_le_comap]
    rintro x ⟨y, hy⟩
    exact ⟨f y, by rw [hfg, hfg, hy]⟩
  have hmin : maximalIdeal A ∈ (I.map f).minimalPrimes := by
    change _ ∈ (I.map (algebraMap R A)).minimalPrimes
    rw [IsLocalization.minimalPrimes_map P.primeCompl A,
      Set.mem_preimage, Localization.AtPrime.under_maximalIdeal]
    exact hP
  have hrad : maximalIdeal A ≤ (I.map f).radical := by
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro Q ⟨hQ, hQp⟩
    exact hmin.2 ⟨hQp, hQ⟩ (le_maximalIdeal hQp.ne_top)
  have h𝔪 : maximalIdeal A ≠ ⊥ := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) z
    have hmem : (b : R) ∈ P := hP.1.2 (show (b : R) ∈ I from ⟨a, hab.symm⟩)
    have hmem' := (IsLocalization.AtPrime.to_map_mem_maximal_iff A P b).mpr hmem
    intro hb
    rw [hb, Ideal.mem_bot] at hmem'
    exact nonZeroDivisors.coe_ne_zero b ((map_eq_zero_iff f
      (IsLocalization.injective A P.primeCompl_le_nonZeroDivisors)).mp hmem')
  exact isDiscreteValuationRing_of_denominator (hJ.of_isLocalization P.primeCompl A)
    hzA h𝔪 (hrad.trans (Ideal.radical_mono hI))

omit [IsIntegrallyClosed R] in
private theorem minimalPrime_span_of_height_one {P : Ideal R} (hP : P.IsPrime)
    (h₁ : P.height = 1) {a : R} (ha : a ∈ P) (ha0 : a ≠ 0) :
    P ∈ (Ideal.span {a}).minimalPrimes := by
  have := hP
  refine ⟨⟨hP, (Ideal.span_singleton_le_iff_mem P).mpr ha⟩, ?_⟩
  rintro Q ⟨hQ, hQa⟩ hQP
  by_contra h
  have hQh : Q.height < (1 : ℕ∞) :=
    (Ideal.height_le_iff (p := P) (n := 1)).mp (by rw [h₁]; rfl) Q hQ (lt_of_le_not_ge hQP h)
  have := hQ
  have hQ0 : Q = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp (Order.lt_one_iff.mp hQh)
  exact ha0 (by simpa only [hQ0, Ideal.mem_bot] using hQa (Ideal.mem_span_singleton_self a))

omit [IsIntegrallyClosed R] in
private theorem denominator_inv_algebraMap {a : R} (ha : a ≠ 0) :
    denominator ((algebraMap R (FractionRing R) a)⁻¹) = Ideal.span {a} := by
  let f := algebraMap R (FractionRing R)
  have ha' : f a ≠ 0 := (map_eq_zero_iff f (IsFractionRing.injective R _)).not.mpr ha
  ext x
  rw [mem_denominator, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, IsFractionRing.injective R (FractionRing R) ?_⟩
    change f x = f (a * b)
    change f b = (f a)⁻¹ * f x at hb
    rw [map_mul, hb, ← mul_assoc, mul_inv_cancel₀ ha', one_mul]
  · rintro ⟨b, rfl⟩
    exact ⟨b, by rw [map_mul, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]⟩

/-- A normal J-2 domain, with no Noetherian hypothesis, satisfies the three Krull conditions. -/
theorem isKrullDomainPred (hJ : IsJ2 R) : IsKrullDomainPred R := by
  refine ⟨?_, ?_, ?_⟩
  · intro P hP h₁
    have : P.IsPrime := hP
    have hP0 : P ≠ ⊥ := fun h => by
      have hzero := Ideal.height_eq_zero_iff_eq_bot.mpr h
      rw [h₁] at hzero
      exact one_ne_zero hzero
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    exact dvr_at_minimalPrime_denominator hJ _ P (by
      rw [denominator_inv_algebraMap ha0]
      exact minimalPrime_span_of_height_one hP h₁ ha ha0)
  · intro z hz
    by_contra! hn
    let I : Ideal R := denominator z
    have hI : I ≠ ⊤ := by
      intro h
      have h1 : (1 : R) ∈ I := h.symm ▸ Submodule.mem_top
      obtain ⟨r, hr⟩ := mem_denominator.mp h1
      exact hn r (by simpa only [map_one, mul_one] using hr)
    obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hI
    have : P.IsPrime := hP.1.1
    have : IsDiscreteValuationRing (Localization.AtPrime P) :=
      dvr_at_minimalPrime_denominator hJ z P hP
    have hh : P.height = 1 := by
      apply (WithBot.coe_inj (α := ℕ∞)).mp
      rw [← IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P),
        IsDiscreteValuationRing.ringKrullDim_eq_one]
      rfl
    obtain ⟨r, s, hs, hr⟩ := hz P hP.1.1 hh
    exact hs (hP.1.2 (show s ∈ I from ⟨r, hr.symm⟩))
  · intro a ha
    exact (finite_minimalPrimes hJ (Ideal.span {a})).subset fun P ⟨hP, h₁, hmem⟩ =>
      minimalPrime_span_of_height_one hP h₁ hmem ha

end J2Krull

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101415 : P_134 R ∧ P_127 R → P_130 R := by
  rintro ⟨⟨hcomm, hJ⟩, hn⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have hdom : IsDomain R := hn.2.1
  have : IsIntegrallyClosed R := hn.2.2
  exact ⟨hcomm, hdom, J2Krull.isKrullDomainPred hJ⟩

end DartLean
