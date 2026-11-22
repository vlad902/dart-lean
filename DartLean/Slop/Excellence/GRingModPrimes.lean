module

public import DartLean.Slop.Excellence.NagataDimOne

@[expose] public section

universe u

namespace DartLean

open IsLocalRing

/-! # G-rings of dimension one, checked prime by prime

`isGrothendieckRing_of_isJapanese_of_dimensionLEOne` (`DartLean/Slop/Excellence/NagataDimOne.lean`) proves
that a Noetherian N-2 *domain* of dimension `≤ 1` is a G-ring.  Its proof only ever looks at the
domains `A ⧸ 𝔮` for primes `𝔮` of `A` (Stacks [07PN](https://stacks.math.columbia.edu/tag/07PN):
formal fibres can be checked on the quotients `A_𝔭 ⧸ q`, and `A_𝔭 ⧸ q` is a localization of
`A ⧸ (q ∩ A)`).  This file records the version without the domain hypothesis:

* `isGrothendieckRing_of_forall_quotient_isJapanese`: a Noetherian ring `A` such that every
  `A ⧸ 𝔮` (`𝔮` prime) is an N-2 domain of dimension `≤ 1` is a G-ring;
* `isGrothendieckRing_of_universallyJapanese_of_krullDimLE_one`: in particular a Noetherian
  universally Japanese (Nagata) ring of Krull dimension `≤ 1` is a G-ring.
-/

/-- **G-ring, checked on the quotients by primes.**  If `A` is Noetherian and for every prime
`𝔮` of `A` the domain `A ⧸ 𝔮` is N-2 and of dimension `≤ 1`, then `A` is a G-ring. -/
theorem isGrothendieckRing_of_forall_quotient_isJapanese (A : Type u) [CommRing A]
    [IsNoetherianRing A]
    (h : ∀ (𝔮 : Ideal A), 𝔮.IsPrime → Ring.DimensionLEOne (A ⧸ 𝔮) ∧ P138.IsJapanese (A ⧸ 𝔮)) :
    IsGrothendieckRing A := by
  classical
  refine ⟨inferInstance, fun p _ ↦ ?_⟩
  have : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  refine hasGeometricallyRegularFormalFibers_of_fibres fun q hq ↦ ?_
  have := hq
  have : Nontrivial (Localization.AtPrime p ⧸ q) := Ideal.Quotient.nontrivial_iff.2 hq.ne_top
  have : IsLocalRing (Localization.AtPrime p ⧸ q) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  refine IsGeomRegularFibre.of_quotient q q.ResidueField ?_
  let := LocQuot.algebra (A := A) q
  have := LocQuot.isLocalization p q
  obtain ⟨hdim, hJ⟩ := h (LocQuot.con (A := A) q) inferInstance
  exact genericFibreGeomRegular_of_isJapanese_of_dimensionLEOne _ hJ
    (LocQuot.img p q) _ q.ResidueField

/-- **A Noetherian universally Japanese ring of Krull dimension `≤ 1` is a G-ring.**  Every
`R ⧸ 𝔮` is a finite-type `R`-algebra and a domain, hence N-2, and has dimension `≤ 1`. -/
theorem isGrothendieckRing_of_universallyJapanese_of_krullDimLE_one (R : Type u) [CommRing R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    (hJ : ∀ (A : Type u) [CommRing A] [Algebra R A], Algebra.FiniteType R A → IsDomain A →
      P138.IsJapanese A) :
    IsGrothendieckRing R := by
  refine isGrothendieckRing_of_forall_quotient_isJapanese R fun 𝔮 h𝔮 ↦ ⟨?_, ?_⟩
  · have : Ring.KrullDimLE 1 (R ⧸ 𝔮) := Ring.krullDimLE_iff.mpr
      ((ringKrullDim_quotient_le 𝔮).trans (Ring.krullDimLE_iff.mp inferInstance))
    exact dimensionLEOne_of_krullDimLE_one _
  · exact hJ (R ⧸ 𝔮) inferInstance (Ideal.Quotient.isDomain 𝔮)

end DartLean
