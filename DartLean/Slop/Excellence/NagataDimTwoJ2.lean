module

public import DartLean.Slop.Excellence.JTwoDimOne
public import DartLean.Slop.RingTheorems.T_100102

@[expose] public section

universe u

namespace DartLean

/-! # A Nagata local ring of dimension `≤ 2` is J-2

Local case.  Let `R` be a Noetherian local ring of
dimension `≤ 2` all of whose quotient domains `R ⧸ 𝔭` are N-2.  For a finite extension `K'` of
`Frac(R ⧸ 𝔭)` the integral closure `R'` of `R ⧸ 𝔭` in `K'` is module-finite (N-2), Noetherian,
integrally closed and of dimension `≤ 2`.  Its maximal ideals lie over the maximal ideal of
`R ⧸ 𝔭`, so for a nonzero `x` in that maximal ideal `D(x) ⊆ Spec R'` consists of non-maximal
primes, i.e. primes of height `≤ 1`; at those `R'` is a field or (normal + Noetherian) a DVR.
So `R'` is J-0, and Stacks 07PC (4) ⟹ (1) (`isJ2_of_forall_hasFiniteJ0Models`) gives J-2. -/

/-- In a Noetherian integrally closed domain, the localization at a prime of height `≤ 1` is a
regular local ring: a field, or a DVR (the first Krull condition). -/
theorem isRegularLocalRing_atPrime_of_height_le_one (B : Type u) [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [IsIntegrallyClosed B] (q : Ideal B) [q.IsPrime] (hq : q.height ≤ 1) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  by_cases h0 : q = ⊥
  · subst h0
    exact isRegularLocalRing_atPrime_bot B
  · have h1 : q.height = 1 := by
      refine le_antisymm hq ?_
      rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
      exact h0
    have : IsDiscreteValuationRing (Localization.AtPrime q) :=
      (isKrullDomainPred_of_isNoetherianRing B).1 q inferInstance h1
    infer_instance

/-- **J-0 for a normal Noetherian domain of dimension `≤ 2`**, given a nonzero `f` lying in every
nonzero maximal ideal: `D(f)` consists of primes of height `≤ 1`, which are regular points. -/
theorem isJ0_of_isIntegrallyClosed_of_ringKrullDim_le_two (B : Type u) [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [IsIntegrallyClosed B] (hdim : ringKrullDim B ≤ 2) {f : B} (hf0 : f ≠ 0)
    (hf : ∀ q : Ideal B, q.IsMaximal → q ≠ ⊥ → f ∈ q) : IsJ0 B := by
  refine ⟨PrimeSpectrum.basicOpen f, (PrimeSpectrum.basicOpen f).isOpen,
    ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa [PrimeSpectrum.mem_basicOpen] using hf0⟩, ?_⟩
  rintro ⟨q, hq⟩ hqf
  have hqf' : f ∉ q := hqf
  change IsRegularLocalRing (Localization.AtPrime q)
  by_cases h0 : q = ⊥
  · subst h0
    exact isRegularLocalRing_atPrime_bot B
  refine isRegularLocalRing_atPrime_of_height_le_one B q ?_
  obtain ⟨M, hM, hqM⟩ := Ideal.exists_le_maximal q hq.ne_top
  have hlt : q < M := lt_of_le_of_ne hqM fun h => by
    subst h
    exact hqf' (hf q hM h0)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h2 : (M.height : WithBot ℕ∞) ≤ 2 := Ideal.height_le_ringKrullDim_of_isPrime.trans hdim
  have h3 : M.height ≤ 2 := WithBot.coe_le_coe.mp h2
  have h4 : q.height + 1 ≤ 2 := h1.trans h3
  have hfin : q.height ≠ ⊤ := by
    intro ht
    rw [ht, top_add] at h4
    exact absurd h4 (by decide)
  lift q.height to ℕ using hfin with n hn
  have : n + 1 ≤ 2 := by exact_mod_cast h4
  exact_mod_cast (by omega : n ≤ 1)

/-- A Noetherian local domain of dimension `≤ 2` which is N-2 has finite J-0 models: the integral
closure in a finite extension of the fraction field is one. -/
theorem hasFiniteJ0Models_of_isJapanese_of_ringKrullDim_le_two (A : Type u) [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] (hdim : ringKrullDim A ≤ 2)
    (hJ : P138.IsJapanese A) : HasFiniteJ0Models A := by
  intro K' _ _ _ _ hfin
  set R' := integralClosure A K'
  have hR'fin : Module.Finite A R' := hJ K' hfin
  have : FiniteDimensional (FractionRing A) K' := hfin
  have hfrac : IsFractionRing R' K' :=
    integralClosure.isFractionRing_of_finite_extension (A := A) (K := FractionRing A) (L := K')
  have : IsNoetherianRing R' := IsNoetherianRing.of_finite A R'
  have : IsIntegrallyClosed R' :=
    integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing A)
  refine ⟨R', hR'fin, hfrac, ?_⟩
  have hinjAK' : Function.Injective (algebraMap A K') := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) K']
    exact (algebraMap (FractionRing A) K').injective.comp (IsFractionRing.injective A _)
  have hinj : Function.Injective (algebraMap A R') := by
    intro x y h
    apply hinjAK'
    have := congrArg Subtype.val h
    simpa using this
  have hdim' : ringKrullDim R' ≤ 2 := TauCeti.ringKrullDim_le_of_isIntegral.trans hdim
  -- a nonzero element of `A` lying in the maximal ideal, unless that ideal is `0`
  obtain ⟨x, hx0, hx⟩ : ∃ x : A, x ≠ 0 ∧ (IsLocalRing.maximalIdeal A = ⊥ ∨
      x ∈ IsLocalRing.maximalIdeal A) := by
    by_cases hm : IsLocalRing.maximalIdeal A = ⊥
    · exact ⟨1, one_ne_zero, Or.inl hm⟩
    · obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
      exact ⟨x, hx0, Or.inr hxm⟩
  refine isJ0_of_isIntegrallyClosed_of_ringKrullDim_le_two R' hdim'
    (f := algebraMap A R' x) (fun h => hx0 (hinj (by rw [h, map_zero]))) ?_
  intro q hq hq0
  have hunder : (q.under A).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal q
  have hum : q.under A = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal hunder
  rcases hx with hm | hm
  · exfalso
    have hlt : (⊥ : Ideal R') < q := bot_lt_iff_ne_bot.mpr hq0
    have := Ideal.IsIntegral.under_lt_under (R := A) hlt
    rw [hum, hm, Ideal.under_def, Ideal.comap_bot_of_injective _ hinj] at this
    exact lt_irrefl _ this
  · rw [← hum] at hm
    exact hm

/-- **Rule Q (local case): a Noetherian local ring of dimension `≤ 2` all of whose quotient
domains are N-2 is J-2.** -/
theorem isJ2_of_isLocalRing_of_ringKrullDim_le_two (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (hdim : ringKrullDim R ≤ 2)
    (hN : ∀ (p : Ideal R) [p.IsPrime], P138.IsJapanese (R ⧸ p)) : IsJ2 R :=
  isJ2_of_forall_hasFiniteJ0Models fun p _ ↦
    have : IsLocalRing (R ⧸ p) := .of_surjective' _ Ideal.Quotient.mk_surjective
    hasFiniteJ0Models_of_isJapanese_of_ringKrullDim_le_two (R ⧸ p)
      ((ringKrullDim_quotient_le p).trans hdim) (hN p)

end DartLean
