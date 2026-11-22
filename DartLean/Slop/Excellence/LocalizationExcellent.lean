module

public import DartLean.Slop.Excellence.DedekindExcellent
public import DartLean.Slop.RingProperties.P_134.Meta
public import DartLean.Slop.RingProperties.P_136.Def
public import DartLean.Slop.RingProperties.P_139.Def

@[expose] public section

namespace DartLean

universe u

/-! # Excellence and universal Japanese-ness pass to localizations

`IsGrothendieckRing.of_isLocalization` (`DartLean/Slop/Excellence/GRingFiniteType.lean`) and `IsJ2.of_isLocalization`
(`Slop/RingProperties/P_134/Meta.lean`) are the two nontrivial halves; universal catenarity is supplied here
by regularity of the localization (`TauCeti.IsRegularRing.of_isLocalization` plus
`isUniversallyCatenaryRing_of_isRegularRing`), which is what the DART rings needing this step
(`ℤ_S`, `ℤ_(2)`, `ℚ[x,y]_{(x,y)}`) actually have.
-/

/-- **A localization of an excellent regular ring is excellent** (`PROP_000136`). -/
theorem P_136_of_isLocalization (R : Type u) [CommRing R] [IsRegularRing R]
    (hG : IsGrothendieckRing R) (hJ : IsJ2 R) (M : Submonoid R) (S : Type u) [CommRing S]
    [Algebra R S] [IsLocalization M S] : P_136 S := by
  dsimp [P_136]
  have : IsRegularRing S := TauCeti.IsRegularRing.of_isLocalization M S
  exact ⟨⟨⟨mul_comm⟩⟩, ⟨hG.of_isLocalization M S, hJ.of_isLocalization M S⟩,
    isUniversallyCatenaryRing_of_isRegularRing S⟩

/-- **A localization of a G-ring which is J-2 is universally Japanese** (`PROP_000139`), by
Stacks 07QV. -/
theorem P_139_of_isLocalization (R : Type u) [CommRing R]
    (hG : IsGrothendieckRing R) (hJ : IsJ2 R) (M : Submonoid R) (S : Type u) [CommRing S]
    [Algebra R S] [IsLocalization M S] : P_139 S := by
  dsimp [P_139]
  exact ⟨⟨⟨mul_comm⟩⟩, universallyJapanese_of_isGrothendieckRing_of_isJ2
    (hG.of_isLocalization M S) (hJ.of_isLocalization M S)⟩

end DartLean
