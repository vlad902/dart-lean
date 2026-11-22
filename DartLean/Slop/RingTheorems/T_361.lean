module

public import DartLean.Slop.RingProperties.P_129.Def
public import DartLean.Slop.RingProperties.P_121.Def
public import DartLean.RingProperties.P_23.Def
public import MathlibPRs.PR32035.RingTheory.Gorenstein.Localization
public import MathlibPRs.PR46236.RingTheory.CompleteIntersection.Gorenstein

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000361`: *"ring is local complete intersection ===> ring is Gorenstein AND ring is
local."*

`P_129` ("local complete intersection") is `IsCompleteIntersectionLocalRing R` (PR #46236), a
class that `extends IsLocalRing R, IsNoetherianRing R`, so both the "ring is local" conjunct
(`P_23`, literally `IsLocalRing R`) and the `IsNoetherianRing R` half of `P_121` ("Gorenstein",
`IsNoetherianRing R ∧ IsGorensteinRing R`) are plain field projections out of the hypothesis.

The content is the remaining `IsGorensteinRing R`, obtained in two steps:

* `IsCompleteIntersectionLocalRing.isGorensteinLocalRing` (PR #46236) gives Gorenstein-ness *at
  `R`'s own maximal ideal*, i.e. `IsGorensteinLocalRing R`;
* `IsGorensteinRing.of_isGorensteinLocalRing` (PR #32035) promotes that to Gorenstein-ness at
  *every* prime, which is what `IsGorensteinRing` (PR #31884, `isGorensteinRing_def`) asks for.
  This is exactly the localization step: for a prime `p ⊆ maximalIdeal R`, `Localization.AtPrime
  p` is a localization of `R` itself (`R` being local, `R` is already its own localization at
  `maximalIdeal R`), and Gorenstein local rings localize to Gorenstein local rings — PR #32035's
  `isGoresteinLocalRing_localization`, which needs the `IsNoetherianRing R` supplied above. -/
@[dart_ring_theorem]
theorem T_361 : P_129 R → P_121 R ∧ P_23 R := by
  dsimp [P_129, P_121, P_23]
  rintro ⟨hcomm, hci⟩
  let := @IsMulCommutative.instCommRing R _ hcomm
  have : IsCompleteIntersectionLocalRing R := hci
  have hloc : IsLocalRing R := inferInstance
  have hnoeth : IsNoetherianRing R := inferInstance
  have : IsGorensteinLocalRing R := IsCompleteIntersectionLocalRing.isGorensteinLocalRing R
  exact ⟨⟨hcomm, hnoeth, IsGorensteinRing.of_isGorensteinLocalRing R⟩, hloc⟩

end DartLean
