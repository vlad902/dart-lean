module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_71.Def
public import DartLean.RingProperties.P_112.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000408`: Prüfer domain ∧ commutative ⟺ commutative ∧ domain ∧ semihereditary
(on the left or right).

DART's side code `4` on `PROP_000071` ("semihereditary") is "on the left or right", formalized
per this repo's convention as `P_71.left R ∨ P_71.right R`.

This is essentially definitional here: `P_112` ("Prüfer domain") is *defined* in this repo as
`IsDomain R ∧ (every f.g. ideal is projective)` wrapped in
`SymmetricRingProperty.ofCommRingProperty`, and `P_71` ("semihereditary") is exactly "every f.g.
(left) ideal is projective".  The only real content is the `∨`: for a commutative ring the
right-handed form `P_71.right R = P_71.left Rᵐᵒᵖ` transfers back to the left-handed one along
`RingEquiv.toOpposite`, which is `RingProperty.left_iff_right_of_isMulCommutative`. -/
@[dart_ring_theorem]
theorem T_408 : P_112 R ∧ P_1 R ↔ P_1 R ∧ P_8 R ∧ (P_71.left R ∨ P_71.right R) := by
  dsimp only [P_112, P_1, P_8, SymmetricRingProperty.coe_apply]
  constructor
  · rintro ⟨⟨hcomm, hdom, hproj⟩, -⟩
    exact ⟨hcomm, hdom, Or.inl hproj⟩
  · rintro ⟨hcomm, hdom, hor⟩
    have hproj : P_71.left R :=
      hor.elim id fun h ↦ (RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr h
    exact ⟨⟨hcomm, hdom, hproj⟩, hcomm⟩

end DartLean
