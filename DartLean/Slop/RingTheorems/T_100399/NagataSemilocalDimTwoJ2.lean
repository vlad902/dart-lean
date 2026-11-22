module

public import DartLean.Slop.Excellence.JTwoDimOne
public import DartLean.Slop.Excellence.ExcellenceRulesBasic

@[expose] public section

universe u

namespace DartLean

namespace NagataDimTwo

/-! # A semilocal Nagata ring of dimension `≤ 2` is J-2

Stacks [07PC](https://stacks.math.columbia.edu/tag/07PC), `(4) ⟹ (1)`
(`isJ2_of_forall_hasFiniteJ0Models`), with finite models given by integral closures: for a prime
`𝔭` and a finite extension `K'` of `κ(𝔭)`, the integral closure `R'` of `R ⧸ 𝔭` in `K'` is
module-finite (N-2), Noetherian, normal, semilocal and of dimension `≤ 2`.  Such a ring is J-0
(`isJ0_of_normal_semilocal_dim_le_two`): the non-maximal primes have height `≤ 1`, so their
localizations are fields or DVRs, and `D(f)` for a nonzero `f` in every maximal ideal is a
nonempty open subset of the regular locus.
-/

/-- A module-finite algebra over a ring with finitely many maximal ideals has finitely many
maximal ideals: maximal ideals contract to maximal ideals (integrality), with finite fibres. -/
theorem finite_maximal_of_finite {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] (h : {m : Ideal R | m.IsMaximal}.Finite) :
    {M : Ideal S | M.IsMaximal}.Finite := by
  refine (h.biUnion fun m _ => Algebra.QuasiFinite.finite_primesOver (S := S) m).subset ?_
  intro M hM
  simp only [Set.mem_iUnion]
  have : M.IsMaximal := hM
  exact ⟨M.under R, Ideal.IsMaximal.under R M, hM.isPrime, ⟨rfl⟩⟩

/-- **A Noetherian normal semilocal domain of dimension `≤ 2` is J-0.** -/
theorem isJ0_of_normal_semilocal_dim_le_two (B : Type u) [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [IsIntegrallyClosed B] (hfin : {M : Ideal B | M.IsMaximal}.Finite)
    (hdim : ringKrullDim B ≤ 2) : IsJ0 B := by
  classical
  by_cases hF : IsField B
  · refine ⟨Set.univ, isOpen_univ, Set.univ_nonempty, fun q _ => ?_⟩
    obtain ⟨q, hq⟩ := q
    have hq0 : q = ⊥ := by
      let := hF.toField
      exact (Ideal.eq_bot_or_top q).resolve_right hq.ne_top
    subst hq0
    exact ExcellenceRulesBasic.isRegularLocalRing_localization_bot B
  have hne : ∀ M : Ideal B, M.IsMaximal → ∃ x ∈ M, x ≠ 0 := by
    intro M hM
    refine (Submodule.ne_bot_iff M).mp fun h => hF ?_
    subst h
    exact Ring.isField_iff_maximal_bot.mpr hM
  let x : Ideal B → B := fun M => if h : M.IsMaximal then (hne M h).choose else 1
  have hx : ∀ M : Ideal B, M.IsMaximal → x M ∈ M ∧ x M ≠ 0 := fun M h => by
    simp only [x, h, ↓reduceDIte]; exact (hne M h).choose_spec
  let f : B := ∏ M ∈ hfin.toFinset, x M
  have hf0 : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun M hM =>
    (hx M (hfin.mem_toFinset.mp hM)).2
  have hfM : ∀ M : Ideal B, M.IsMaximal → f ∈ M := fun M hM =>
    M.mem_of_dvd (Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.mpr hM)) (hx M hM).1
  refine ⟨PrimeSpectrum.basicOpen f, (PrimeSpectrum.basicOpen f).isOpen,
    ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa [PrimeSpectrum.mem_basicOpen] using hf0⟩, ?_⟩
  rintro ⟨q, hq⟩ hfq
  change f ∉ q at hfq
  change IsRegularLocalRing (Localization.AtPrime q)
  by_cases hq0 : q = ⊥
  · subst hq0
    exact ExcellenceRulesBasic.isRegularLocalRing_localization_bot B
  obtain ⟨M, hM, hqM⟩ := Ideal.exists_le_maximal q hq.ne_top
  have hlt : q < M := lt_of_le_of_ne hqM fun h => hfq (h ▸ hfM M hM)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (I := q) (J := M) hlt
  have h2 : M.height ≤ 2 := by
    have := (Ideal.height_le_ringKrullDim_of_isPrime (I := M)).trans hdim
    exact WithBot.coe_le_coe.mp this
  have hqh : q.height ≤ 1 := by
    have h3 : q.height + 1 ≤ 2 := h1.trans h2
    generalize q.height = n at h3 ⊢
    induction n using ENat.recTopCoe with
    | top => simp at h3
    | coe n =>
      norm_cast at h3 ⊢
      omega
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  have : IsDomain (Localization.AtPrime q) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ q.primeCompl_le_nonZeroDivisors
  have : IsIntegrallyClosed (Localization.AtPrime q) :=
    isIntegrallyClosed_of_isLocalization _ q.primeCompl q.primeCompl_le_nonZeroDivisors
  have : Ring.KrullDimLE 1 (Localization.AtPrime q) := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q]
    exact_mod_cast hqh
  have := dimensionLEOne_of_krullDimLE_one (Localization.AtPrime q)
  have : IsDedekindDomain (Localization.AtPrime q) := {}
  infer_instance

/-- **A semilocal Noetherian ring of dimension `≤ 2` all of whose finite-type domains are N-2
(DaRT's Nagata, `P_140`) is J-2.** -/
theorem isJ2_of_semilocal_dim_le_two (R : Type u) [CommRing R] [IsNoetherianRing R]
    (hN : ∀ (A : Type u) [CommRing A] [Algebra R A], Algebra.FiniteType R A → IsDomain A →
      P138.IsJapanese A)
    (hfin : {m : Ideal R | m.IsMaximal}.Finite) (hdim : ringKrullDim R ≤ 2) : IsJ2 R := by
  refine isJ2_of_forall_hasFiniteJ0Models fun p _ => ?_
  intro K' _ _ _ _ hfinK
  have hJ : P138.IsJapanese (R ⧸ p) :=
    hN (R ⧸ p) (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective)
      (Ideal.Quotient.isDomain p)
  set R' := integralClosure (R ⧸ p) K'
  have hR'fin : Module.Finite (R ⧸ p) R' := hJ K' hfinK
  have : FiniteDimensional (FractionRing (R ⧸ p)) K' := hfinK
  have hfrac : IsFractionRing R' K' :=
    integralClosure.isFractionRing_of_finite_extension (A := R ⧸ p) (K := FractionRing (R ⧸ p))
      (L := K')
  have : IsNoetherianRing R' := IsNoetherianRing.of_finite (R ⧸ p) R'
  have : IsIntegrallyClosed R' :=
    integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing (R ⧸ p))
  have hfinp : {m : Ideal (R ⧸ p) | m.IsMaximal}.Finite := finite_maximal_of_finite hfin
  have hdim' : ringKrullDim R' ≤ 2 :=
    (TauCeti.ringKrullDim_le_of_isIntegral (R := R ⧸ p) (S := R')).trans
      ((ringKrullDim_quotient_le p).trans hdim)
  exact ⟨R', hR'fin, hfrac,
    isJ0_of_normal_semilocal_dim_le_two R' (finite_maximal_of_finite hfinp) hdim'⟩

end NagataDimTwo

end DartLean
