module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch

@[expose] public section

universe u

namespace DartLean

/-! # `T_644` — right principally injective ⟹ right mininjective

DaRT `LOG_000644`, side codes `3:95 ⟹ 3:179`; no citation in DaRT.  Right-handed reading
(side `3 ↦ .right`); the row is not symmetric, so the engine also applies the left mirror
`T_644_left`. -/

variable {R : Type u} [Ring R]

/-- **T_644**: right principally injective ⟹ right mininjective. -/
@[dart_ring_theorem]
theorem T_644 : P_95.right R → P_179.right R := fun h =>
  MinInjKasch.P_179_left_of_P_95 (R := Rᵐᵒᵖ) h

/-- **T_644, mirror**: left principally injective ⟹ left mininjective. -/
theorem T_644_left : P_95.left R → P_179.left R := MinInjKasch.P_179_left_of_P_95

end DartLean
