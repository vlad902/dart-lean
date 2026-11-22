module

public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import DartLean.Slop.RingProperties.P_141.Def
public import TauCeti.RingTheory.RegularLocalRing.Descent
public import DartLean.Slop.Excellence.RegularLocusCriterion

@[expose] public section

universe u

open Polynomial IsLocalRing Ideal

namespace DartLean

/-! # The regular locus of a polynomial ring

For a commutative ring `R` write `π = PrimeSpectrum.comap (C : R →+* R[X])`.  The headline result
is the **exact** description of the regular locus of `R[X]` (`regularLocus_polynomial`):

`Reg(Spec R[X]) = π ⁻¹' Reg(Spec R)`,

together with surjectivity of `π` (`comap_C_surjective`).  These are what make `MP_12` true for
`P_141` (J-1) and `P_142` (J-0): openness and non-empty-openness both transport along the
continuous surjection `π`.

**No Noetherian hypothesis on `R` is needed anywhere.**  `IsRegularLocalRing` bundles
`IsNoetherianRing`, so a hypothesis of the form "`𝔮` is a regular point" already supplies all the
Noetherianity used, and in the descent direction Noetherianity of `R_𝔮` is *deduced* (faithfully
flat descent) rather than assumed.  This is why the polynomial column behaves better than the
power-series one, where the analogous `MP_14` statements are false for non-Noetherian rings.

The two inclusions:

* `⊇` (**ascent**, `isRegularLocalRing_localizationAtPrime_polynomial`): the pointwise content of
  Mathlib's `Polynomial.isRegularRing_of_isRegularRing`, whose proof only ever uses the regularity
  hypothesis on `R` at the single prime `p.comap C`.  That proof's localization skeleton is
  repeated here with the global `[IsRegularRing R]` hypothesis replaced by regularity at
  `p.comap C` alone.  Conceptually: the fibre of `R[X]` over `𝔮` is the honest polynomial ring
  `κ(𝔮)[X]`, a PID, hence regular — the exact point where the power series case (whose fibre over
  `𝔮` is `S⁻¹(R⧸𝔮)⟦X⟧`, *not* `κ(𝔮)⟦X⟧`) diverges.
* `⊆` (**descent**): for a prime `𝔭` of `R[X]` lying over `𝔮`, the *extended* prime `𝔮[X]` is
  contained in `𝔭`, so `R[X]_{𝔮[X]}` is a localization of the regular local ring `R[X]_𝔭` and is
  therefore regular (`DartLean.isRegularLocalRing_atPrime_of_le`, Serre); and
  `R_𝔮 → R[X]_{𝔮[X]}` is a faithfully flat local map with *field* closed fibre `κ(𝔮)(X)`, so
  `isRegularLocalRing_of_faithfullyFlat_of_map_maximalIdeal` descends
  regularity (`isRegularLocalRing_localizationAtPrime_of_map_C`).  Passing through the extended
  prime `𝔮[X]` is what avoids the general (homological) flat-local descent theorem: at `𝔮[X]` the
  closed fibre is a field, which is the case that can be done by hand.
-/

/-- **Pointwise ascent of regularity along `R → R[X]`.**  If `R_𝔮` is a regular local ring, where
`𝔮 = 𝔭 ∩ R`, then `R[X]_𝔭` is a regular local ring.

This is the pointwise content of Mathlib's `Polynomial.isRegularRing_of_isRegularRing`; the proof
is that proof's localization skeleton (`Polynomial.isLocalization` +
`IsLocalization.isLocalization_isLocalization_atPrime_isLocalization` +
`IsLocalization.under_map_of_isPrime_disjoint`) followed by Mathlib's genuinely pointwise
`Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal`. -/
theorem isRegularLocalRing_localizationAtPrime_polynomial {R : Type u} [CommRing R]
    (p : Ideal R[X]) [hp : p.IsPrime]
    (h : IsRegularLocalRing (Localization.AtPrime (p.comap (C : R →+* R[X])))) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  set q := p.comap (C : R →+* R[X]) with hq
  have : q.IsPrime := Ideal.comap_isPrime C p
  have _ : IsRegularLocalRing (Localization.AtPrime q) := h
  let S := (Localization.AtPrime q)[X]
  let pc := Submonoid.map (C : R →+* R[X]).toMonoidHom q.primeCompl
  let _ : Algebra R[X] S := Polynomial.algebra R (Localization.AtPrime q)
  have : IsLocalization pc S := Polynomial.isLocalization _ _
  let pS := p.map (algebraMap R[X] S)
  have disj : Disjoint (pc : Set R[X]) (p : Set R[X]) := by
    simpa [pc, q] using! Set.disjoint_image_left.mpr
      (Set.disjoint_compl_left_iff_subset.mpr (fun _ a ↦ a))
  have : pS.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint pc _ _ ‹_› disj
  have : IsLocalization.AtPrime (Localization.AtPrime pS) p := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
      (Localization.AtPrime pS) pS
    exact (IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj).symm
  have eq : Ideal.comap C pS = maximalIdeal (Localization.AtPrime q) := by
    rw [← IsLocalization.map_under q.primeCompl _ (Ideal.comap C pS),
      ← IsLocalization.map_under q.primeCompl _ (maximalIdeal (Localization.AtPrime q))]
    simp only [Ideal.comap_comap, S, pS]
    rw [← Polynomial.algebraMap_eq (R := Localization.AtPrime q),
      ← IsScalarTower.algebraMap_eq R (Localization.AtPrime q) (Localization.AtPrime q)[X],
      IsScalarTower.algebraMap_eq R R[X] (Localization.AtPrime q)[X], ← Ideal.comap_comap,
      ← Ideal.under_def R[X], IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj]
    simp [q, IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q]
  have hreg : IsRegularLocalRing (Localization.AtPrime pS) :=
    Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal
      (Localization.AtPrime q) pS eq
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime pS)
    (IsLocalization.algEquiv p.primeCompl
      (Localization.AtPrime pS) (Localization.AtPrime p)).toRingEquiv

/-- **Ascent, in terms of the regular locus**: `π ⁻¹' Reg(Spec R) ⊆ Reg(Spec R[X])` for
`π = PrimeSpectrum.comap C`. -/
theorem preimage_regularLocus_subset_regularLocus_polynomial (R : Type u) [CommRing R] :
    PrimeSpectrum.comap (C : R →+* R[X]) ⁻¹' regularLocus R ⊆ regularLocus R[X] := by
  intro p hp
  exact isRegularLocalRing_localizationAtPrime_polynomial p.asIdeal hp

/-- `𝔮[X] ∩ R = 𝔮`: the extension of an ideal to `R[X]` contracts back to itself. -/
theorem comap_C_map_C (R : Type u) [CommRing R] (q : Ideal R) :
    (q.map (C : R →+* R[X])).comap (C : R →+* R[X]) = q := by
  refine le_antisymm (fun a ha ↦ ?_) Ideal.le_comap_map
  have := (Ideal.mem_map_C_iff).mp (Ideal.mem_comap.mp ha) 0
  simpa using this

/-- **Pointwise descent of regularity along `R → R[X]`, at the extended prime `𝔮[X]`.**

If `R[X]_{𝔮[X]}` is a regular local ring then so is `R_𝔮`.

The extension `R_𝔮 → R[X]_{𝔮[X]}` is a *faithfully flat local* map whose closed fibre is the
**field** `κ(𝔮)(X)` — `𝔮 R_𝔮[X]` is already maximal in `R_𝔮[X]` localized at itself — so
`isRegularLocalRing_of_faithfullyFlat_of_map_maximalIdeal` applies.
No Noetherian hypothesis on `R` is needed: it is descended from `R[X]_{𝔮[X]}`, which is Noetherian
because `IsRegularLocalRing` bundles `IsNoetherianRing`.

The localization plumbing (`Polynomial.isLocalization` +
`IsLocalization.isLocalization_isLocalization_atPrime_isLocalization` +
`IsLocalization.under_map_of_isPrime_disjoint`) is the same as in the ascent direction: it
identifies `R[X]_{𝔮[X]}` with `A[X]` localized at `𝔪_A[X]`, `A := R_𝔮`. -/
theorem isRegularLocalRing_localizationAtPrime_of_map_C {R : Type u} [CommRing R]
    (q : Ideal R) [hq : q.IsPrime]
    (h : IsRegularLocalRing (Localization.AtPrime (q.map (C : R →+* R[X])))) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  set A := Localization.AtPrime q with hA
  set p : Ideal R[X] := q.map (C : R →+* R[X]) with hp
  have : p.IsPrime := by rw [hp]; infer_instance
  let pc := Submonoid.map (C : R →+* R[X]).toMonoidHom q.primeCompl
  let : Algebra R[X] A[X] := Polynomial.algebra R A
  have : IsLocalization pc A[X] := Polynomial.isLocalization _ _
  set pS : Ideal A[X] := p.map (algebraMap R[X] A[X]) with hpS
  have disj : Disjoint (pc : Set R[X]) (p : Set R[X]) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hmem
    refine hs ?_
    have hco : ((C : R →+* R[X]) s).coeff 0 ∈ q := (Ideal.mem_map_C_iff.mp (hp ▸ hmem)) 0
    rwa [Polynomial.coeff_C_zero] at hco
  have : pS.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint pc _ _ ‹_› disj
  have : IsLocalization.AtPrime (Localization.AtPrime pS) p := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
      (Localization.AtPrime pS) pS
    exact (IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj).symm
  -- transfer the regularity hypothesis from `R[X]_p` to `A[X]_{pS}`
  have hregB : IsRegularLocalRing (Localization.AtPrime pS) :=
    IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime p)
      ((IsLocalization.algEquiv p.primeCompl (Localization.AtPrime pS)
        (Localization.AtPrime p)).toRingEquiv).symm
  -- `pS` is the extension of the maximal ideal of `A`
  have hmapPS : pS = (maximalIdeal A).map (C : A →+* A[X]) := by
    rw [hpS, hp, Ideal.map_map, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
    congr 1
    rw [← Polynomial.algebraMap_eq (R := A), ← Polynomial.algebraMap_eq (R := R),
      ← IsScalarTower.algebraMap_eq R R[X] A[X], ← IsScalarTower.algebraMap_eq R A A[X]]
  -- hence `𝔪_A · A[X]_{pS} = 𝔪_{A[X]_{pS}}`
  have hmm : (maximalIdeal A).map (algebraMap A (Localization.AtPrime pS)) =
      maximalIdeal (Localization.AtPrime pS) := by
    have h1 : pS.map (algebraMap A[X] (Localization.AtPrime pS)) =
        maximalIdeal (Localization.AtPrime pS) := Localization.AtPrime.map_eq_maximalIdeal
    rw [← h1]
    have h2 := congrArg (Ideal.map (algebraMap A[X] (Localization.AtPrime pS))) hmapPS
    rw [h2, Ideal.map_map]
    congr 1
  have : IsLocalHom (algebraMap A (Localization.AtPrime pS)) :=
    ((IsLocalRing.local_hom_tfae (algebraMap A (Localization.AtPrime pS))).out 3 1).mp
      (le_of_eq hmm)
  have hff := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := A) (B := Localization.AtPrime pS)
  exact TauCeti.IsRegularLocalRing.of_faithfullyFlat (R := A) (S := Localization.AtPrime pS)

/-- **The regular locus of `R[X]` is exactly the preimage of the regular locus of `R`.**

`⊇` is the ascent `isRegularLocalRing_localizationAtPrime_polynomial`; `⊆` is descent: for a prime
`𝔭` of `R[X]` with `𝔮 = 𝔭 ∩ R`, the extended prime `𝔮[X]` is *contained* in `𝔭`, so
`R[X]_{𝔮[X]}` is a localization of the regular local ring `R[X]_𝔭` and is therefore regular, and
`isRegularLocalRing_localizationAtPrime_of_map_C` descends regularity from `R[X]_{𝔮[X]}` to `R_𝔮`.

No Noetherian hypothesis on `R` is needed in either direction. -/
theorem regularLocus_polynomial (R : Type u) [CommRing R] :
    regularLocus R[X] = PrimeSpectrum.comap (C : R →+* R[X]) ⁻¹' regularLocus R := by
  refine Set.Subset.antisymm (fun P hP ↦ ?_)
    (preimage_regularLocus_subset_regularLocus_polynomial R)
  have hPprime : P.asIdeal.IsPrime := P.isPrime
  set q : Ideal R := P.asIdeal.comap (C : R →+* R[X]) with hq
  have _ : q.IsPrime := Ideal.comap_isPrime C P.asIdeal
  have hle : q.map (C : R →+* R[X]) ≤ P.asIdeal := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hreg : IsRegularLocalRing (Localization.AtPrime (q.map (C : R →+* R[X]))) :=
    DartLean.isRegularLocalRing_atPrime_of_le hle hP
  exact isRegularLocalRing_localizationAtPrime_of_map_C q hreg

/-- The map `Spec R[X] → Spec R` is **surjective**: `𝔮[X]` is a prime of `R[X]` lying over `𝔮`. -/
theorem comap_C_surjective (R : Type u) [CommRing R] :
    Function.Surjective (PrimeSpectrum.comap (C : R →+* R[X])) := by
  intro q
  have : q.asIdeal.IsPrime := q.isPrime
  refine ⟨⟨q.asIdeal.map (C : R →+* R[X]), inferInstance⟩, ?_⟩
  exact PrimeSpectrum.ext (comap_C_map_C R q.asIdeal)

end DartLean
