module

public import DartLean.Slop.CommutativeAlgebra.GenericSmoothness
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.Excellence.RegularLocusCriterion
public import DartLean.Slop.CommutativeAlgebra.RegularQuotient
public import TauCeti.RingTheory.KrullDimension.Quotient

@[expose] public section

universe u

namespace DartLean

open IsLocalRing Order

/-! # Stacks [07P9]: `R ⧸ 𝔭` J-0 for all `𝔭` implies `R` is J-1 -/

section SpreadOut

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- **Spreading out a regular point.**  If `R_𝔭` is a regular local ring, there are a finite set
`s ⊆ 𝔭` with at most `height 𝔭` elements and a `g ∉ 𝔭` such that `𝔭 R_q = (s) R_q` for every prime
`q ⊇ 𝔭` avoiding `g`. -/
theorem exists_spread_out_of_isRegularLocalRing (p : Ideal R) [hp : p.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime p)) :
    ∃ (s : Set R) (g : R), s ⊆ (p : Set R) ∧ s.Finite ∧ (s.ncard : ℕ∞) ≤ p.height ∧ g ∉ p ∧
      ∀ (q : Ideal R) (_ : q.IsPrime), p ≤ q → g ∉ q →
        p.map (algebraMap R (Localization.AtPrime q)) =
          (Ideal.span s).map (algebraMap R (Localization.AtPrime q)) := by
  classical
  set Rp := Localization.AtPrime p with hRp
  have hmax : p.map (algebraMap R Rp) = maximalIdeal Rp := Localization.AtPrime.map_eq_maximalIdeal
  have hcomap : (maximalIdeal Rp).comap (algebraMap R Rp) = p :=
    IsLocalization.AtPrime.under_maximalIdeal Rp p
  set T := (maximalIdeal Rp).generators with hT
  have hTfin : T.Finite := (IsNoetherian.noetherian _).finite_generators
  have hTspan : Submodule.span Rp T = maximalIdeal Rp := Submodule.span_generators _
  have hTcard : T.ncard = (maximalIdeal Rp).spanFinrank :=
    (IsNoetherian.noetherian _).generators_ncard
  choose xy hxy using fun z : Rp => IsLocalization.surj (M := p.primeCompl) (S := Rp) z
  set num : Rp → R := fun z => (xy z).1 with hnumdef
  set den : Rp → p.primeCompl := fun z => (xy z).2 with hdendef
  have hkey : ∀ z : Rp, z * algebraMap R Rp (den z : R) = algebraMap R Rp (num z) := hxy
  set s : Set R := num '' T with hs
  have hsfin : s.Finite := hTfin.image _
  have hTmem : ∀ t ∈ T, t ∈ maximalIdeal Rp := fun t ht ↦ hTspan ▸ Submodule.subset_span ht
  have hsub : s ⊆ (p : Set R) := by
    rintro _ ⟨t, ht, rfl⟩
    have : algebraMap R Rp (num t) ∈ maximalIdeal Rp := by
      rw [← hkey t]
      exact Ideal.mul_mem_right _ _ (hTmem t ht)
    simpa [← hcomap] using this
  have hspaneq : (Ideal.span s).map (algebraMap R Rp) = p.map (algebraMap R Rp) := by
    refine le_antisymm (Ideal.map_mono (Ideal.span_le.mpr hsub)) ?_
    rw [hmax, ← hTspan, Ideal.submodule_span_eq, Ideal.span_le]
    intro t ht
    have hmem : algebraMap R Rp (num t) ∈ (Ideal.span s).map (algebraMap R Rp) :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨t, ht, rfl⟩)
    rw [← hkey t] at hmem
    obtain ⟨u, hu⟩ := IsLocalization.map_units Rp (den t)
    have : t = t * algebraMap R Rp (den t : R) * (↑u⁻¹ : Rp) := by
      rw [← hu]; simp
    rw [this]
    exact Ideal.mul_mem_right _ _ hmem
  have hcard : (s.ncard : ℕ∞) ≤ p.height := by
    have h1 : ((maximalIdeal Rp).spanFinrank : WithBot ℕ∞) = ringKrullDim Rp :=
      (isRegularLocalRing_iff Rp).mp hreg
    have h2 : ringKrullDim Rp = (p.height : WithBot ℕ∞) :=
      IsLocalization.AtPrime.ringKrullDim_eq_height p Rp
    have h3 : ((maximalIdeal Rp).spanFinrank : ℕ∞) = p.height := by
      exact_mod_cast h1.trans h2
    calc (s.ncard : ℕ∞) ≤ (T.ncard : ℕ∞) := by exact_mod_cast Set.ncard_image_le hTfin
      _ = ((maximalIdeal Rp).spanFinrank : ℕ∞) := by rw [hTcard]
      _ = p.height := h3
  -- spread out: clear the denominators of a finite generating set of `p`
  obtain ⟨t, ht⟩ : (p : Ideal R).FG := IsNoetherian.noetherian p
  have hex : ∀ b : R, b ∈ t → ∃ c : R, c ∈ p.primeCompl ∧ c * b ∈ Ideal.span s := by
    intro b hb
    have hb' : algebraMap R Rp b ∈ (Ideal.span s).map (algebraMap R Rp) := by
      rw [hspaneq]
      exact Ideal.mem_map_of_mem _ (ht ▸ Ideal.subset_span hb)
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl Rp _ b).mp hb'
  choose! c hc hcs using hex
  refine ⟨s, ∏ b ∈ t, c b, hsub, hsfin, hcard, ?_, ?_⟩
  · exact (Submonoid.prod_mem p.primeCompl fun b hb ↦ hc b hb :
      (∏ b ∈ t, c b) ∈ p.primeCompl)
  · intro q hq hpq hg
    have hcq : ∀ b ∈ t, c b ∉ q := by
      intro b hb hmem
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem c hb
      exact hg (by rw [hk]; exact Ideal.mul_mem_right k q hmem)
    refine le_antisymm ?_ (Ideal.map_mono (Ideal.span_le.mpr hsub))
    rw [← ht, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime q) (⟨c b, hcq b hb⟩ : q.primeCompl)
    have hmem : algebraMap R (Localization.AtPrime q) (c b * b) ∈
        (Ideal.span s).map (algebraMap R (Localization.AtPrime q)) :=
      Ideal.mem_map_of_mem _ (hcs b hb)
    rw [map_mul] at hmem
    have hb2 : algebraMap R (Localization.AtPrime q) b =
        (↑u⁻¹ : Localization.AtPrime q) *
          (algebraMap R (Localization.AtPrime q) (c b) *
            algebraMap R (Localization.AtPrime q) b) := by
      rw [← mul_assoc, ← hu]
      simp
    rw [hb2]
    exact Ideal.mul_mem_left _ _ hmem

end SpreadOut

section J1

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- **Stacks [07P9]** (Lemma 15.48.3): if `R ⧸ 𝔭` is J-0 for every prime `𝔭` of a Noetherian ring
`R`, then `R` is J-1, i.e. the regular locus of `Spec R` is open.

The proof uses the criterion `isOpen_regularLocus_iff` (Stacks [07P8]) and, at a regular point
`𝔭`, the spreading out `exists_spread_out_of_isRegularLocalRing`.  Stacks concludes with a regular
sequence argument (Algebra 10.106.3 + 10.68.6 + 10.106.7); the shorter route taken here is a pure
dimension count: for `q ⊇ 𝔭` in the relevant basic open, `𝔭 R_q` is generated by
`c ≤ height 𝔭 = height 𝔭R_q` elements and `R_q ⧸ 𝔭R_q ≅ (R ⧸ 𝔭)_q` is regular, so
`embdim R_q ≤ c + dim (R_q ⧸ 𝔭R_q) ≤ height 𝔭R_q + dim (R_q ⧸ 𝔭R_q) ≤ dim R_q`. -/
@[stacks 07P9]
theorem isOpen_regularLocus_of_forall_quotient_isJ0
    (h : ∀ (p : Ideal R) (_ : p.IsPrime), IsJ0 (R ⧸ p)) :
    IsOpen (regularLocus R) := by
  rw [isOpen_regularLocus_iff]
  rintro ⟨p, hp⟩ hP
  have hp' : p.IsPrime := hp
  obtain ⟨s, g, hsub, hsfin, hcard, hgp, hspread⟩ :=
    exists_spread_out_of_isRegularLocalRing p hP
  obtain ⟨abar, ha0, hasub⟩ := exists_ne_zero_basicOpen_subset_regularLocus (h p hp')
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective abar
  have hap : a ∉ p := fun hc ↦ ha0 (Ideal.Quotient.eq_zero_iff_mem.mpr hc)
  refine ⟨(PrimeSpectrum.basicOpen (a * g) : Set (PrimeSpectrum R)),
    (PrimeSpectrum.basicOpen (a * g)).isOpen, ⟨⟨p, hp⟩, ?_, ?_⟩, ?_⟩
  · simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    exact fun hc ↦ (hp'.mem_or_mem hc).elim hap hgp
  · exact (PrimeSpectrum.mem_zeroLocus _ _).mpr le_rfl
  · rintro ⟨q, hq⟩ ⟨hmemV, hzl⟩
    have hq' : q.IsPrime := hq
    have hpq : p ≤ q := (PrimeSpectrum.mem_zeroLocus _ _).mp hzl
    have hagq : a * g ∉ q := by
      simpa [PrimeSpectrum.mem_basicOpen] using hmemV
    have haq : a ∉ q := fun hc ↦ hagq (Ideal.mul_mem_right _ _ hc)
    have hgq : g ∉ q := fun hc ↦ hagq (Ideal.mul_mem_left _ _ hc)
    change IsRegularLocalRing (Localization.AtPrime q)
    set A := Localization.AtPrime q with hA
    set P : Ideal A := p.map (algebraMap R A) with hPdef
    have hdisj : Disjoint (q.primeCompl : Set R) (p : Set R) :=
      Set.disjoint_compl_left_iff_subset.mpr hpq
    have hPprime : P.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl A p hp' hdisj
    -- `A ⧸ P ≅ (R ⧸ p)` localized at `q ⧸ p`, hence regular local
    have hqb : (q.map (Ideal.Quotient.mk p)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa using hpq)
    have hregbar : IsRegularLocalRing (Localization.AtPrime (q.map (Ideal.Quotient.mk p))) :=
      hasub ((PrimeSpectrum.mem_basicOpen (Ideal.Quotient.mk p a)
        (⟨q.map (Ideal.Quotient.mk p), hqb⟩ : PrimeSpectrum (R ⧸ p))).mpr
        (by rwa [Ideal.mem_quotient_iff_mem hpq]))
    have hsubmon : Submonoid.map (Ideal.Quotient.mk p) q.primeCompl
        = (q.map (Ideal.Quotient.mk p)).primeCompl := by
      ext x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Ideal.mem_quotient_iff_mem hpq]
      refine ⟨?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
      rintro ⟨z, hz, hzy⟩ hyq
      exact hz ((Ideal.mem_quotient_iff_mem hpq).mp
        (hzy ▸ (Ideal.mem_quotient_iff_mem hpq).mpr hyq))
    have i2 : IsLocalization (Submonoid.map (Ideal.Quotient.mk p) q.primeCompl) (A ⧸ P) :=
      IsLocalization.of_surjective q.primeCompl A (Ideal.Quotient.mk p)
        Ideal.Quotient.mk_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective rfl
        (by simp [hPdef])
    rw [hsubmon] at i2
    have hregAP : IsRegularLocalRing (A ⧸ P) :=
      IsRegularLocalRing.of_ringEquiv
        (IsLocalization.algEquiv (q.map (Ideal.Quotient.mk p)).primeCompl
          (Localization.AtPrime (q.map (Ideal.Quotient.mk p))) (A ⧸ P)).toRingEquiv
    -- `P` is generated by the image of `s`
    have hPspan : Ideal.span ((algebraMap R A) '' s) = P := by
      rw [hPdef, hspread q hq' hpq hgq, Ideal.map_span]
    have hsA : ((algebraMap R A) '' s).Finite := hsfin.image _
    have hbound :=
      spanFinrank_maximalIdeal_le_quotient_add_ncard_of_span (R := A) hsA hPspan
    -- height of `P`
    have hPheight : P.height = p.height :=
      IsLocalization.height_map_of_disjoint q.primeCompl p hdisj
    have hncardle : (((algebraMap R A) '' s).ncard : ℕ∞) ≤ P.height := by
      rw [hPheight]
      exact le_trans (by exact_mod_cast Set.ncard_image_le hsfin) hcard
    have hAPreg : ((maximalIdeal (A ⧸ P)).spanFinrank : WithBot ℕ∞) = ringKrullDim (A ⧸ P) :=
      hregAP.spanFinrank_maximalIdeal
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le A ?_
    calc ((maximalIdeal A).spanFinrank : WithBot ℕ∞)
        ≤ (((maximalIdeal (A ⧸ P)).spanFinrank : WithBot ℕ∞)
            + (((algebraMap R A) '' s).ncard : WithBot ℕ∞)) := by exact_mod_cast hbound
      _ = ringKrullDim (A ⧸ P) + (((algebraMap R A) '' s).ncard : WithBot ℕ∞) := by rw [hAPreg]
      _ ≤ ringKrullDim (A ⧸ P) + (P.height : WithBot ℕ∞) := by
          gcongr
          exact_mod_cast hncardle
      _ ≤ ringKrullDim A := by
          rw [add_comm]
          exact Ideal.height_add_ringKrullDim_quotient_le P

/-- **Stacks [07PC]**, the implication `(2) ⟹ (1)` of Nagata's criterion for J-2: if every
finite-type `R`-algebra which is a domain is J-0, then `R` is J-2.

With [07P9] in hand this is bookkeeping: a finite-type `R`-algebra `A` is J-1 as soon as `A ⧸ q`
is J-0 for every prime `q`, and `A ⧸ q` is again a finite-type `R`-algebra which is a domain. -/
@[stacks 07PC "(2) ⟹ (1)"]
theorem isJ2_of_forall_finiteType_domain_isJ0
    (h : ∀ (S : Type u) [CommRing S] [Algebra R S], Algebra.FiniteType R S → IsDomain S → IsJ0 S) :
    IsJ2 R := by
  intro A _ _ hft
  have hnoeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  rw [isClosed_compl_iff]
  refine isOpen_regularLocus_of_forall_quotient_isJ0 (fun q hq ↦ ?_)
  have hq' : q.IsPrime := hq
  have hdom : IsDomain (A ⧸ q) := Ideal.Quotient.isDomain q
  have hAq : Algebra.FiniteType A (A ⧸ q) :=
    RingHom.FiniteType.of_surjective (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  exact h (A ⧸ q) (hft.trans hAq) hdom

end J1

end DartLean
