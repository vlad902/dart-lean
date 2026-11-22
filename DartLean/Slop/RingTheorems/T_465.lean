module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_133.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000465`: *"ring is Grothendieck `===>` ring is Noetherian on the left and right."*

`P_133` ("Grothendieck", a G-ring) is by definition `IsNoetherianRing R` together with geometric
regularity of the formal fibers of every localization `R_p`, so the Noetherian half is a direct
projection. DART's side code `1` ("on the left and right") on `PROP_000064` is formalized as
`P_64.left R ∧ P_64.right R`; since `P_133` is `commutative_only`, the ring is commutative and the
right-handed half follows from the left one via `RingProperty.right_of_isMulCommutative`. -/
@[dart_ring_theorem]
theorem T_465 : P_133 R → P_64.left R ∧ P_64.right R := by
  dsimp only [P_133, SymmetricRingProperty.coe_apply, IsGrothendieckRing]
  rintro ⟨hcomm, hnoeth, -⟩
  have hl : P_64.left R := hnoeth
  exact ⟨hl, RingProperty.right_of_isMulCommutative hcomm hl⟩

end DartLean
