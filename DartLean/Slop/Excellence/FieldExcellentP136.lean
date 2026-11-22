module

public import DartLean.Slop.Excellence.FieldExcellent
public import DartLean.Slop.RingProperties.P_134.Meta
public import DartLean.Slop.RingProperties.P_136.Def

@[expose] public section

namespace DartLean

universe u

/-! # Finite-type algebras over a field, and their localizations, are excellent

The `PROP_000136` packaging of `DartLean/Slop/Excellence/FieldExcellent.lean` (the field analogue of
`P_136_of_finiteType_int`), plus its localization: excellence passes to localizations (EGA IV
7.8.3 (ii); Matsumura, *Commutative Ring Theory*, §32, Theorem 32.2), conjunct by conjunct via
`IsGrothendieckRing.of_isLocalization`, `IsJ2.of_isLocalization` and
`IsUniversallyCatenaryRing.of_isLocalization`.
-/

variable {K : Type u} [Field K] (A : Type u) [CommRing A] [Algebra K A]
  (hft : Algebra.FiniteType K A)

include hft

/-- **A finitely generated algebra over a field is excellent** (`PROP_000136`). -/
theorem P_136_of_finiteType_field : P_136 A := by
  dsimp [P_136]
  exact ⟨⟨⟨mul_comm⟩⟩, ⟨isGrothendieckRing_of_finiteType_field A hft,
    isJ2_of_finiteType_field A hft⟩, isUniversallyCatenaryRing_of_finiteType_field A hft⟩

/-- **A localization of a finitely generated algebra over a field is excellent**
(`PROP_000136`). -/
theorem P_136_of_isLocalization_of_finiteType_field (M : Submonoid A) (S : Type u) [CommRing S]
    [Algebra A S] [IsLocalization M S] : P_136 S := by
  dsimp [P_136]
  exact ⟨⟨⟨mul_comm⟩⟩, ⟨(isGrothendieckRing_of_finiteType_field A hft).of_isLocalization M S,
    (isJ2_of_finiteType_field A hft).of_isLocalization M S⟩,
    (isUniversallyCatenaryRing_of_finiteType_field A hft).of_isLocalization M S⟩

end DartLean
