module

public import DartLean.Slop.CommutativeAlgebra.NormalityCriterion
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization

@[expose] public section

universe u

/-!
# The normal locus of a Noetherian domain is open once one `R_f` is normal

This module proves **Stacks [0332](https://stacks.math.columbia.edu/tag/0332)** (Algebra, Lemma
10.161.14): *for a Noetherian domain `R` with a nonzero `f` such that `R_f` is normal, the set of
primes `p` with `R_p` normal is open in `Spec R`.*

Stacks proves it with Serre's criterion `(R1) + (S2)`.  The proof
here instead runs through this repo's Serre-free normality criterion
`DartLean.isNormalRing_of_forall_isPrime` (Stacks
[0C22](https://stacks.math.columbia.edu/tag/0C22), `DartLean/Slop/CommutativeAlgebra/NormalityCriterion.lean`), whose
contrapositive says: if `R_p` is not normal then some `R_q` with `q ⊆ p` is not normal *and* has
no regular pair in its maximal ideal.  Feeding `x = f` into "no regular pair" makes every element
of `q R_q` a zerodivisor on `R_q / f R_q`, so prime avoidance puts `q R_q` in
`Ass(R_q / f R_q)`, and descent of associated primes along the localization (Stacks
[0310](https://stacks.math.columbia.edu/tag/0310)(2)) puts `q` in the *finite* set
`Ass(R / f R)`.  Hence the non-normal locus is the union of the finitely many `V(q)`,
`q ∈ Ass(R/fR)` with `R_q` non-normal.

The bridge between the two — that `R_q ⧸ f R_q` really is the localization of the `R`-module
`R ⧸ f R` — is `DartLean.quotAwayMap` together with `DartLean.localized'_span_singleton`, which
identifies Mathlib's `Submodule.localized'` of a principal ideal with the principal ideal on the
image.
-/

namespace DartLean

open IsLocalRing

/-! ## The normal locus -/

/-- The **normal locus** of `Spec R`: the primes `p` at which `R_p` is integrally closed.

For `R` a domain every localization `R_p` is automatically a domain, so this is exactly the set of
primes at which `R_p` is a normal domain, i.e. the set `U` of Stacks
[0332](https://stacks.math.columbia.edu/tag/0332). -/
def normalLocus (R : Type u) [CommRing R] : Set (PrimeSpectrum R) :=
  {p | IsIntegrallyClosed (Localization.AtPrime p.asIdeal)}

section Generization

variable {R : Type u} [CommRing R] [IsDomain R]

/-- **Integral closedness descends to further localizations.**  If `S = M⁻¹R` is integrally
closed (with `M` consisting of nonzerodivisors) and `M ≤ R ∖ q`, then `R_q`, being a localization
of `S`, is integrally closed too. -/
theorem isIntegrallyClosed_localization_of_submonoid_le {M : Submonoid R}
    (hM : M ≤ nonZeroDivisors R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S]
    (hS : IsIntegrallyClosed S) {q : Ideal R} [q.IsPrime] (hle : M ≤ q.primeCompl) :
    IsIntegrallyClosed (Localization.AtPrime q) := by
  have hdom : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hM
  let _ : Algebra S (Localization.AtPrime q) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe S (Localization.AtPrime q) M q.primeCompl hle
  have _ : IsScalarTower R S (Localization.AtPrime q) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le S (Localization.AtPrime q) M
      q.primeCompl hle
  have _ : IsLocalization (q.primeCompl.map (algebraMap R S)) (Localization.AtPrime q) :=
    IsLocalization.isLocalization_of_submonoid_le S (Localization.AtPrime q) M q.primeCompl hle
  refine isIntegrallyClosed_of_isLocalization (R := S) (Localization.AtPrime q)
    (q.primeCompl.map (algebraMap R S)) ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_nonZeroDivisors_iff_ne_zero]
  have hy0 : y ≠ 0 := fun h ↦ hy (h ▸ q.zero_mem)
  exact fun hcon ↦ hy0 (IsLocalization.injective S hM (by simpa using hcon))

/-- **Normality passes to smaller primes.**  If `q ≤ p` are primes of a domain `R` and `R_p` is
integrally closed, so is `R_q`. -/
theorem isIntegrallyClosed_localization_of_le {q p : Ideal R} [q.IsPrime] [p.IsPrime] (hle : q ≤ p)
    (h : IsIntegrallyClosed (Localization.AtPrime p)) :
    IsIntegrallyClosed (Localization.AtPrime q) :=
  isIntegrallyClosed_localization_of_submonoid_le p.primeCompl_le_nonZeroDivisors
    (Localization.AtPrime p) h (fun _ hx hxq ↦ hx (hle hxq))

/-- **Off the vanishing locus of `f`, normality of `R_f` is inherited.** -/
theorem isIntegrallyClosed_localization_of_notMem {f : R}
    (hf : IsIntegrallyClosed (Localization.Away f)) {q : Ideal R} [hq : q.IsPrime] (hfq : f ∉ q) :
    IsIntegrallyClosed (Localization.AtPrime q) := by
  have hle : Submonoid.powers f ≤ q.primeCompl := by
    rintro _ ⟨n, rfl⟩
    exact fun hmem ↦ hfq (hq.mem_of_pow_mem n hmem)
  have hf0 : f ≠ 0 := fun h ↦ hfq (h ▸ q.zero_mem)
  refine isIntegrallyClosed_localization_of_submonoid_le ?_ (Localization.Away f) hf hle
  rintro _ ⟨n, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hf0)

/-- A normal ring which is a domain is integrally closed. -/
theorem IsNormalRing.isIntegrallyClosed {A : Type u} [CommRing A] [IsDomain A]
    (h : IsNormalRing A) : IsIntegrallyClosed A :=
  IsIntegrallyClosed.of_localization_maximal fun p _ hp ↦ (h p hp.isPrime).2

end Generization

/-! ## `R_q ⧸ f R_q` is the localization of `R ⧸ f R` -/

section LocalizedQuotient

variable {R : Type u} [CommRing R] (q : Ideal R) [q.IsPrime] (f : R)

/-- The image of `Ideal.span {f}` in the local ring `R_q`. -/
abbrev spanAway : Ideal (Localization.AtPrime q) :=
  Ideal.span {algebraMap R (Localization.AtPrime q) f}

/-- The localization of the ideal `f R` inside `R_q` is `f R_q`: Mathlib's
`Submodule.localized'` of a principal ideal is the principal ideal on the image. -/
theorem localized'_span_singleton :
    (Ideal.span {f}).localized' (Localization.AtPrime q) q.primeCompl
        (Algebra.linearMap R (Localization.AtPrime q)) = spanAway q f := by
  rw [Submodule.localized'_eq_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    simp only [Algebra.linearMap_apply, map_mul, SetLike.mem_coe]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [spanAway, Ideal.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨f, Ideal.mem_span_singleton_self f, rfl⟩

/-- The canonical `R`-linear map `R ⧸ f R → R_q ⧸ f R_q`, presented so that Mathlib's
`IsLocalizedModule.toLocalizedQuotient'` instance applies to it. -/
noncomputable def quotAwayMap :
    (R ⧸ Ideal.span {f}) →ₗ[R] (Localization.AtPrime q ⧸
      (Ideal.span {f}).localized' (Localization.AtPrime q) q.primeCompl
        (Algebra.linearMap R (Localization.AtPrime q))) :=
  Submodule.toLocalizedQuotient' (Localization.AtPrime q) q.primeCompl
    (Algebra.linearMap R (Localization.AtPrime q)) (Ideal.span {f})

instance : IsLocalizedModule q.primeCompl (quotAwayMap q f) :=
  IsLocalizedModule.toLocalizedQuotient' _ _ _ _

/-- **Descent of associated primes along `R → R_q`** (Stacks
[0310](https://stacks.math.columbia.edu/tag/0310)(2)).  If the maximal ideal of `R_q` is an
associated prime of `R_q ⧸ f R_q`, then `q` is an associated prime of `R ⧸ f R`. -/
theorem mem_associatedPrimes_of_maximalIdeal_mem [IsNoetherianRing R]
    (h : maximalIdeal (Localization.AtPrime q) ∈
      associatedPrimes (Localization.AtPrime q) (Localization.AtPrime q ⧸ spanAway q f)) :
    q ∈ associatedPrimes R (R ⧸ Ideal.span {f}) := by
  have hcm : (maximalIdeal (Localization.AtPrime q)).comap
      (algebraMap R (Localization.AtPrime q)) = q := Localization.AtPrime.under_maximalIdeal
  rw [← localized'_span_singleton q f] at h
  have key :=
    Module.associatedPrimes.comap_mem_associatedPrimes_of_mem_associatedPrimes_of_isLocalizedModule_of_fg
      q.primeCompl (quotAwayMap q f) (maximalIdeal (Localization.AtPrime q)) h
      (by rw [hcm]; exact (isNoetherianRing_iff_ideal_fg R).mp ‹_› q)
  rwa [hcm] at key

end LocalizedQuotient

/-! ## Associated primes from the absence of a regular pair -/

section RegularPair

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- **If no regular pair starts at `x`, the maximal ideal is associated to `A ⧸ xA`.**

`¬ IsRegularPair x y` for a nonzerodivisor `x` says exactly that `y` is a zerodivisor on `A ⧸ xA`.
If that holds for every `y ∈ 𝔪`, then `𝔪` is contained in the union of the (finitely many)
associated primes of `A ⧸ xA`, so prime avoidance puts `𝔪` inside one of them, and maximality
forces equality. -/
theorem maximalIdeal_mem_associatedPrimes_of_forall_not_isRegularPair {x : A}
    (hx : IsSMulRegular A x) (hnp : ∀ y ∈ maximalIdeal A, ¬ IsRegularPair x y) :
    maximalIdeal A ∈ associatedPrimes A (A ⧸ Ideal.span {x}) := by
  classical
  have hfin := associatedPrimes.finite A (A ⧸ Ideal.span {x})
  have hsub : ((maximalIdeal A : Ideal A) : Set A) ⊆
      ⋃ p ∈ associatedPrimes A (A ⧸ Ideal.span {x}), (p : Set A) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors A (A ⧸ Ideal.span {x})]
    intro y hy
    have hy' : ¬ ∀ u : A, x ∣ y * u → x ∣ u := fun hcon ↦ hnp y hy ⟨hx, hcon⟩
    simp only [not_forall] at hy'
    obtain ⟨u, hxu, hnu⟩ := hy'
    refine ⟨Ideal.Quotient.mk _ u, ?_, ?_⟩
    · simpa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] using hnu
    · have h0 : (Ideal.Quotient.mk (Ideal.span {x})) (y * u) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hxu)
      rw [map_mul] at h0
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
      exact h0
  obtain ⟨p, hp, hle⟩ :=
    (Ideal.subset_union_prime_finite hfin (f := id) 0 0 (fun _ h _ _ ↦ h.isPrime)).1 (by
      simpa using hsub)
  have : p = maximalIdeal A := (IsLocalRing.le_maximalIdeal hp.isPrime.ne_top).antisymm hle
  exact this ▸ hp

end RegularPair

/-! ## Stacks 0332 -/

section Stacks0332

/-- A regular pair transports along a ring isomorphism. -/
theorem IsRegularPair.of_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    {x y : A} (h : IsRegularPair x y) : IsRegularPair (e x) (e y) where
  isSMulRegular := by
    intro a b hab
    simp only [smul_eq_mul] at hab
    have h1 : x * e.symm a = x * e.symm b := by
      have := congrArg e.symm hab
      simpa using this
    have h2 : e.symm a = e.symm b := h.isSMulRegular (by simpa [smul_eq_mul] using h1)
    simpa using congrArg e h2
  dvd_of_dvd_mul u hu := by
    obtain ⟨v, rfl⟩ := e.surjective u
    have h1 : x ∣ y * v := by
      have := map_dvd (e.symm : B →+* A) hu
      simpa using this
    exact map_dvd (e : A →+* B) (h.dvd_of_dvd_mul v h1)

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- **The core step of Stacks [0332](https://stacks.math.columbia.edu/tag/0332).**  If `R_P` is
not integrally closed, there is a prime `q ≤ P` which is an *associated prime of `R ⧸ f R`* and at
which `R` is again not integrally closed.

The Serre-free normality criterion `isNormalRing_of_forall_isPrime` (Stacks 0C22) produces a prime
`Q` of `R_P` at which the localization is not integrally closed and whose maximal ideal contains
no regular pair.  Taking `q` to be its contraction and feeding `x = f` (which lies in `q`, since
otherwise `R_q` would be a localization of the integrally closed `R_f`) into "no regular pair"
makes every element of `q R_q` a zerodivisor on `R_q ⧸ f R_q`; prime avoidance and Stacks 0310(2)
then place `q` in `Ass(R ⧸ f R)`. -/
theorem exists_associatedPrime_le_of_not_isIntegrallyClosed {f : R} (hf0 : f ≠ 0)
    (hf : ∀ (q : Ideal R) (_ : q.IsPrime), f ∉ q → IsIntegrallyClosed (Localization.AtPrime q))
    (P : Ideal R) [P.IsPrime]
    (hP : ¬ IsIntegrallyClosed (Localization.AtPrime P)) :
    ∃ (q : Ideal R) (_hq : q.IsPrime), q ∈ associatedPrimes R (R ⧸ Ideal.span {f}) ∧ q ≤ P ∧
      ¬ IsIntegrallyClosed (Localization.AtPrime q) := by
  have hAdom : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have hAnoeth : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  obtain ⟨Q, hQ, hbad⟩ : ∃ (Q : Ideal (Localization.AtPrime P)) (_ : Q.IsPrime),
      ¬ ((IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q)) ∨
        ∃ a b : Localization.AtPrime Q, a ∈ maximalIdeal (Localization.AtPrime Q) ∧
          b ∈ maximalIdeal (Localization.AtPrime Q) ∧ IsRegularPair a b) := by
    by_contra hcon
    refine hP (IsNormalRing.isIntegrallyClosed
      (isNormalRing_of_forall_isPrime (Localization.AtPrime P) fun Q hQ ↦ ?_))
    by_contra hQbad
    exact hcon ⟨Q, hQ, hQbad⟩
  have _ : Q.IsPrime := hQ
  set q : Ideal R := Q.comap (algebraMap R (Localization.AtPrime P)) with hqdef
  have hqp : q.IsPrime := by rw [hqdef]; exact Ideal.comap_isPrime _ _
  -- `R_q ≃ (R_P)_Q`.
  have e : Localization.AtPrime q ≃ₐ[R] Localization.AtPrime Q :=
    IsLocalization.localizationLocalizationAtPrimeIsoLocalization P.primeCompl Q
  have hQdom : IsDomain (Localization.AtPrime Q) :=
    IsLocalization.isDomain_localization Q.primeCompl_le_nonZeroDivisors
  -- (c) `R_q` is not integrally closed.
  have hqnic : ¬ IsIntegrallyClosed (Localization.AtPrime q) := fun hic ↦
    hbad (Or.inl ⟨hQdom, IsIntegrallyClosed.of_equiv e.toRingEquiv⟩)
  -- (b) `q ≤ P`.
  have hqP : q ≤ P := by
    have hmono := Ideal.comap_mono (f := algebraMap R (Localization.AtPrime P))
      (IsLocalRing.le_maximalIdeal hQ.ne_top)
    rwa [show (maximalIdeal (Localization.AtPrime P)).comap
      (algebraMap R (Localization.AtPrime P)) = P from
      Localization.AtPrime.under_maximalIdeal] at hmono
  -- `f ∈ q`, else `R_q` would be a localization of the integrally closed `R_f`.
  have hfq : f ∈ q := by
    by_contra hno
    exact hqnic (hf q hqp hno)
  refine ⟨q, hqp, ?_, hqP, hqnic⟩
  -- (a) `q ∈ Ass(R ⧸ f R)`.
  have hqdom : IsDomain (Localization.AtPrime q) :=
    IsLocalization.isDomain_localization q.primeCompl_le_nonZeroDivisors
  have hqnoeth : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  refine mem_associatedPrimes_of_maximalIdeal_mem q f
    (maximalIdeal_mem_associatedPrimes_of_forall_not_isRegularPair ?_ ?_)
  · -- `f` is a nonzerodivisor in `R_q`
    have hne : algebraMap R (Localization.AtPrime q) f ≠ 0 := fun hc ↦ hf0
      (IsLocalization.injective (Localization.AtPrime q) q.primeCompl_le_nonZeroDivisors
        (by simpa using hc))
    exact fun a b hab ↦ mul_left_cancel₀ hne hab
  · intro y hy hpair
    refine hbad (Or.inr ⟨e (algebraMap R (Localization.AtPrime q) f), e y, ?_, ?_,
      hpair.of_ringEquiv e.toRingEquiv⟩)
    · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact ((IsLocalRing.mem_maximalIdeal _).mp
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ q f).mpr hfq))
        (by simpa using hu.map (e.symm.toRingEquiv : Localization.AtPrime Q ≃+* _))
    · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact ((IsLocalRing.mem_maximalIdeal _).mp hy)
        (by simpa using hu.map (e.symm.toRingEquiv : Localization.AtPrime Q ≃+* _))

/-- **Stacks [0332](https://stacks.math.columbia.edu/tag/0332)** (Algebra, Lemma 10.161.14):
*for a Noetherian domain `R` with a nonzero `f` such that `R_f` is normal, the normal locus of
`Spec R` is open.*

The complement is the union of the closed sets `V(q)` over those associated primes `q` of
`R ⧸ f R` whose `V(q)` misses the normal locus entirely — a finite union, because a Noetherian
ring has only finitely many associated primes for a finite module. -/
@[stacks 0332]
theorem isOpen_normalLocus {f : R} (hf0 : f ≠ 0)
    (hf : ∀ (q : Ideal R) (_ : q.IsPrime), f ∉ q → IsIntegrallyClosed (Localization.AtPrime q)) :
    IsOpen (normalLocus R) := by
  classical
  rw [← isClosed_compl_iff]
  have hfin : {p ∈ associatedPrimes R (R ⧸ Ideal.span {f}) |
      PrimeSpectrum.zeroLocus (p : Set R) ⊆ (normalLocus R)ᶜ}.Finite :=
    (associatedPrimes.finite R (R ⧸ Ideal.span {f})).subset fun _ hp ↦ hp.1
  have key : (normalLocus R)ᶜ = ⋃ p ∈ {p ∈ associatedPrimes R (R ⧸ Ideal.span {f}) |
      PrimeSpectrum.zeroLocus (p : Set R) ⊆ (normalLocus R)ᶜ},
      PrimeSpectrum.zeroLocus (p : Set R) := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun p hp ↦ hp.2)
    have _ : x.asIdeal.IsPrime := x.isPrime
    obtain ⟨q, hqp, hqass, hqle, hqnic⟩ :=
      exists_associatedPrime_le_of_not_isIntegrallyClosed hf0 hf x.asIdeal hx
    have _ : q.IsPrime := hqp
    refine Set.mem_iUnion₂.mpr ⟨q, ⟨hqass, fun y hy ↦ ?_⟩, ?_⟩
    · have _ : y.asIdeal.IsPrime := y.isPrime
      intro hycon
      exact hqnic (isIntegrallyClosed_localization_of_le
        (SetLike.coe_subset_coe.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hy)) hycon)
    · exact (PrimeSpectrum.mem_zeroLocus _ _).mpr (SetLike.coe_subset_coe.mpr hqle)
  rw [key]
  exact hfin.isClosed_biUnion fun p _ ↦ PrimeSpectrum.isClosed_zeroLocus _

/-- **Stacks [0332](https://stacks.math.columbia.edu/tag/0332)**, in the form the hypothesis is
usually met: a nonzero `f` with `R_f` integrally closed. -/
theorem isOpen_normalLocus_of_away {f : R} (hf0 : f ≠ 0)
    (hf : IsIntegrallyClosed (Localization.Away f)) : IsOpen (normalLocus R) :=
  isOpen_normalLocus hf0 fun _ _ hfq ↦ isIntegrallyClosed_localization_of_notMem hf hfq

/-- **Stacks [0332](https://stacks.math.columbia.edu/tag/0332)** for a `IsNormalRing` hypothesis. -/
theorem isOpen_normalLocus_of_isNormalRing_away {f : R} (hf0 : f ≠ 0)
    (hf : IsNormalRing (Localization.Away f)) : IsOpen (normalLocus R) := by
  have hdom : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers f) (by
      rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hf0))
  exact isOpen_normalLocus_of_away hf0 hf.isIntegrallyClosed

end Stacks0332

end DartLean
