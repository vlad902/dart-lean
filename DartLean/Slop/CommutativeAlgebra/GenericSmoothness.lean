module

public import DartLean.Slop.CommutativeAlgebra.SmoothRegular
public import TauCeti.RingTheory.Smooth.Regular
public import DartLean.Slop.RingProperties.P_141.Def
public import Mathlib.RingTheory.Smooth.Locus

@[expose] public section

universe u

namespace DartLean

open Algebra

/-! # Generic smoothness and the J-0 condition: Stacks [07ND] and [07PB]

This file supplies the next two links of the chain behind `isJ2_of_isAdicComplete`
(`DartLean/Slop/Excellence/Excellence.lean`), i.e. of
Stacks [07PJ](https://stacks.math.columbia.edu/tag/07PJ)(2).

* `isSmoothAt_bot_of_formallySmooth_fractionField` is the half of Stacks
  [07ND](https://stacks.math.columbia.edu/tag/07ND) (= Algebra Lemma 10.140.9) that [07PB]
  consumes: for an injective map of domains `R → S` whose induced extension of fraction fields
  `L/K` is separable, `R → S` is smooth at the generic point `(0)` of `Spec S`.

  Under mathlib's `Algebra.IsSmoothAt R q := Algebra.FormallySmooth R (Localization.AtPrime q)`
  this is *much* cheaper than Stacks' route through `S ⊗_R K`: smoothness at `(0)` is literally
  formal smoothness of `R → L`, which is the composition of the localization `R → K` (formally
  étale) with `K → L`.  So the entire content is packaged in the hypothesis
  `Algebra.FormallySmooth K L`, which for a *finite* separable `L/K` is
  `Algebra.FormallyEtale.of_isSeparable`, and for a general separably generated `L/K` is
  `Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable`.

* `IsJ0` is the J-0 condition (Stacks [07P5](https://stacks.math.columbia.edu/tag/07P5)): the
  regular locus of `Spec R` contains a nonempty open.  `isJ0_iff_exists_ne_zero` is the usual
  reformulation for a domain.

* `isJ0_of_isJ0_of_formallySmooth` is **Stacks [07PB]** (= Lemma 15.48.5): *if `R` is a Noetherian
  J-0 domain, `R → S` is injective of finite type, `S` is a domain and `Frac S / Frac R` is
  separable, then `S` is J-0.*  The proof is Stacks': localize `R` to make it regular, use [07ND]
  to make `S` smooth after a principal localization, then apply
  `TauCeti.IsRegularRing.of_smooth` = Stacks [07NF].
-/

section SmoothAt

variable {R S : Type u} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]

/-- **Stacks [07ND]** (Algebra Lemma 10.140.9), the direction consumed by [07PB]: an injective
finite-type map of domains `R → S` with separable induced extension of fraction fields is smooth
at the generic point `(0)` of `Spec S`.

The separability hypothesis is packaged as `Algebra.FormallySmooth K L`; note that no finiteness
hypothesis on `R → S` is needed for this direction. -/
@[stacks 07ND "the direction used by 07PB"]
theorem isSmoothAt_bot_of_formallySmooth_fractionField
    (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L]
    [Algebra.FormallySmooth K L] :
    Algebra.IsSmoothAt R (⊥ : Ideal S) := by
  have h1 : Algebra.FormallySmooth R K :=
    Algebra.FormallySmooth.of_isLocalization (M := nonZeroDivisors R)
  have h2 : Algebra.FormallySmooth R L := Algebra.FormallySmooth.comp R K L
  have hloc : IsLocalization ((⊥ : Ideal S).primeCompl) L := by
    rw [Ideal.primeCompl_bot]
    infer_instance
  have e : Localization.AtPrime (⊥ : Ideal S) ≃ₐ[S] L :=
    IsLocalization.algEquiv ((⊥ : Ideal S).primeCompl) _ _
  exact Algebra.FormallySmooth.of_equiv (e.restrictScalars R).symm

/-- The finite-separable special case of `isSmoothAt_bot_of_formallySmooth_fractionField`: this is
the hypothesis shape that Stacks [07PI](https://stacks.math.columbia.edu/tag/07PI) produces (a
complete local domain is finite over a power series ring). -/
theorem isSmoothAt_bot_of_isSeparable_fractionField
    (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L]
    [Algebra.IsSeparable K L] :
    Algebra.IsSmoothAt R (⊥ : Ideal S) :=
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  isSmoothAt_bot_of_formallySmooth_fractionField K L

end SmoothAt

section J0

/-- The **J-0** condition, Stacks [07P5](https://stacks.math.columbia.edu/tag/07P5): the regular
locus of `Spec R` contains a nonempty open subset. -/
@[stacks 07P5]
def IsJ0 (R : Type u) [CommRing R] : Prop :=
  ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus R

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

omit [IsDomain R] in
/-- A basic open inside the regular locus gives a regular localization.  (Same statement as
`DartLean.isRegularRing_away_of_basicOpen_subset_regularLocus` in `DartLean/Slop/Excellence/UniversallyJapanese.lean`, repeated
here to keep this file off that file's import chain.) -/
theorem isRegularRing_away_of_basicOpen_subset_regularLocus (f : R)
    (hf : (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ⊆ regularLocus R) :
    IsRegularRing (Localization.Away f) := by
  have : IsNoetherianRing (Localization.Away f) :=
    IsLocalization.isNoetherianRing (Submonoid.powers f) _ inferInstance
  rw [isRegularRing_iff]
  intro P hP
  have hpp : (P.comap (algebraMap R (Localization.Away f))).IsPrime := Ideal.comap_isPrime _ _
  have hfnot : f ∉ P.comap (algebraMap R (Localization.Away f)) := fun hmem ↦
    hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
      (IsLocalization.map_units (Localization.Away f) ⟨f, Submonoid.mem_powers f⟩))
  have hreg : IsRegularLocalRing
      (Localization.AtPrime (P.comap (algebraMap R (Localization.Away f)))) :=
    hf (show (⟨_, hpp⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen f from hfnot)
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization
      (Submonoid.powers f) P).toRingEquiv

omit [IsDomain R] [IsNoetherianRing R] in
/-- **J-0 for a domain, as a basic open**: since `Spec R` is irreducible, a nonempty open inside
the regular locus can be shrunk to a basic open `D(f)` with `f ≠ 0`. -/
theorem exists_ne_zero_basicOpen_subset_regularLocus (h : IsJ0 R) :
    ∃ f : R, f ≠ 0 ∧
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ⊆ regularLocus R := by
  obtain ⟨U, hUopen, ⟨p, hp⟩, hUsub⟩ := h
  obtain ⟨-, ⟨f, rfl⟩, hmem, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hUopen
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hmem (Ideal.zero_mem _)
  exact ⟨f, hf0, hsub.trans hUsub⟩

/-- **J-0 for a Noetherian domain**: the regular locus contains a nonempty open iff some principal
localization `R_f` (`f ≠ 0`) is a regular ring. -/
theorem isJ0_iff_exists_ne_zero :
    IsJ0 R ↔ ∃ f : R, f ≠ 0 ∧ IsRegularRing (Localization.Away f) := by
  constructor
  · intro h
    obtain ⟨f, hf0, hsub⟩ := exists_ne_zero_basicOpen_subset_regularLocus h
    exact ⟨f, hf0, isRegularRing_away_of_basicOpen_subset_regularLocus f hsub⟩
  · rintro ⟨f, hf0, hreg⟩
    refine ⟨(PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)),
      (PrimeSpectrum.basicOpen f).isOpen, ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩, ?_⟩
    · simpa [PrimeSpectrum.mem_basicOpen, Ideal.mem_bot] using hf0
    · intro q hq
      exact isRegularLocalRing_atPrime_of_isRegularRing_away R hreg q.asIdeal
        ((PrimeSpectrum.mem_basicOpen _ _).mp hq)

end J0

section J0Ascent

variable {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [IsNoetherianRing R]
  [Algebra R S] [Algebra.FiniteType R S]

omit [IsDomain R] in
/-- The engine of **Stacks [07PB]**: if `R → S` is an injective finite-type map of domains which
is smooth at the generic point of `Spec S`, and `R_f` is regular for some `f ≠ 0`, then `S_g` is
regular for some `g ≠ 0`.

`Algebra.IsSmoothAt.exists_notMem_smooth` spreads smoothness at `(0)` out to a principal
localization `S_{g₀}`; base-changing that smooth map along `R → R_f` (which is what
`RingHom.Smooth.isStableUnderBaseChange.localizationPreserves` does) makes `S_{f g₀}` smooth over
the *regular* ring `R_f`, and `TauCeti.IsRegularRing.of_smooth` (Stacks [07NF]) finishes. -/
theorem exists_ne_zero_isRegularRing_away_of_isSmoothAt
    (hinj : Function.Injective (algebraMap R S))
    [Algebra.IsSmoothAt R (⊥ : Ideal S)]
    (f : R) (hf0 : f ≠ 0) (hfreg : IsRegularRing (Localization.Away f)) :
    ∃ g : S, g ≠ 0 ∧ IsRegularRing (Localization.Away g) := by
  have : Algebra.FinitePresentation R S :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨g₀, hg₀, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R (⊥ : Ideal S)
  have hg₀0 : g₀ ≠ 0 := by simpa [Ideal.mem_bot] using hg₀
  set S₀ := Localization.Away g₀ with hS₀
  set T := Localization.Away (algebraMap R S₀ f) with hT
  have hmap : Submonoid.map (algebraMap R S₀) (Submonoid.powers f) =
      Submonoid.powers (algebraMap R S₀ f) := Submonoid.map_powers _ _
  have : IsLocalization (Submonoid.map (algebraMap R S₀) (Submonoid.powers f)) T := by
    rw [hmap]; infer_instance
  have hsmooth : RingHom.Smooth (algebraMap R S₀) := RingHom.smooth_algebraMap.mpr hsm
  have key := RingHom.Smooth.isStableUnderBaseChange.localizationPreserves
    (algebraMap R S₀) (Submonoid.powers f) (Localization.Away f) T hsmooth
  let _ : Algebra (Localization.Away f) T :=
    (IsLocalization.map T (algebraMap R S₀) (Submonoid.le_comap_map (Submonoid.powers f))
      : Localization.Away f →+* T).toAlgebra
  have : Algebra.Smooth (Localization.Away f) T := key
  have : IsRegularRing (Localization.Away f) := hfreg
  have hTreg : IsRegularRing T := TauCeti.IsRegularRing.of_smooth (R := Localization.Away f) (S := T)
  -- `T` is the localization of `S` away from `(algebraMap R S f) * g₀`
  have : IsLocalization.Away (algebraMap S S₀ (algebraMap R S f)) T := by
    rw [← IsScalarTower.algebraMap_apply R S S₀]
    infer_instance
  have : IsLocalization.Away (algebraMap R S f * g₀) T :=
    IsLocalization.Away.mul (R := S) (S := S₀) T g₀ (algebraMap R S f)
  refine ⟨algebraMap R S f * g₀, ?_, ?_⟩
  · exact mul_ne_zero (fun h ↦ hf0 (hinj (by simpa using h))) hg₀0
  · exact IsRegularRing.of_ringEquiv
      (IsLocalization.algEquiv (Submonoid.powers (algebraMap R S f * g₀)) T
        (Localization.Away (algebraMap R S f * g₀))).toRingEquiv

/-- **Stacks [07PB]** (Lemma 15.48.5): *let `R → S` be a ring map with `R` a Noetherian J-0
domain, `R → S` injective of finite type, `S` a domain, and the induced extension of fraction
fields separable.  Then `S` is J-0.* -/
@[stacks 07PB]
theorem isJ0_of_isJ0_of_formallySmooth (hinj : Function.Injective (algebraMap R S))
    (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L] [Algebra.FormallySmooth K L]
    (hR : IsJ0 R) : IsJ0 S := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have : Algebra.IsSmoothAt R (⊥ : Ideal S) :=
    isSmoothAt_bot_of_formallySmooth_fractionField K L
  obtain ⟨f, hf0, hfreg⟩ := isJ0_iff_exists_ne_zero.mp hR
  exact isJ0_iff_exists_ne_zero.mpr
    (exists_ne_zero_isRegularRing_away_of_isSmoothAt hinj f hf0 hfreg)

/-- The finite-separable case of **Stacks [07PB]**, which is what Stacks
[07PI](https://stacks.math.columbia.edu/tag/07PI) consumes. -/
theorem isJ0_of_isJ0_of_isSeparable (hinj : Function.Injective (algebraMap R S))
    (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L] [Algebra.IsSeparable K L]
    (hR : IsJ0 R) : IsJ0 S :=
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  isJ0_of_isJ0_of_formallySmooth hinj K L hR

end J0Ascent

end DartLean
