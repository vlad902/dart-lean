module

public import DartLean.RingProperties.P_66.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_168.Def
public import DartLean.Slop.Valuation.FGCStructure

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000538`: *"ring is countable AND ring is FGC `===>` ring is principal ideal ring
on the left and right."*

Sidedness: the conclusion carries DART side code 1 ("on the left and right"), so it is
`P_66.left R ∧ P_66.right R` per this repo's convention. `P_168` (FGC) is `commutative_only`, so
the right-handed half is free from the left-handed one via
`RingProperty.right_of_isMulCommutative`; all the content is in `P_66.left R`.

The proof is Shores–Wiegand's Theorem 6.9 in two moves: an FGC ring is Bézout, and a countable
FGC ring is Noetherian (`DartLean.IsFGCRing.isNoetherianRing_of_countable`, proved in
`DartLean/Slop/Valuation/FGCStructure.lean` from the structure theorem; its cardinality core is
`DartLean/Slop/Completion/CountableMaximal.lean`). -/
@[dart_ring_theorem]
theorem T_538 : P_149 R ∧ P_168 R → P_66.left R ∧ P_66.right R := by
  dsimp [P_149, P_168, P_66, RingProperty.left, RingProperty.right]
  rintro ⟨hcount, hcomm, hfgc⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hleft : IsPrincipalIdealRing R := by
    have : Countable R := hcount
    have : IsNoetherianRing R := DartLean.IsFGCRing.isNoetherianRing_of_countable hfgc
    have : IsBezout R := isBezout_of_isFGCRing hfgc
    exact isPrincipalIdealRing_of_isNoetherianRing_of_isBezout
  exact ⟨hleft, RingProperty.right_of_isMulCommutative (P := P_66) hcomm hleft⟩

end DartLean
