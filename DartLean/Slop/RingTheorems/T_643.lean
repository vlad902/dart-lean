module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch

@[expose] public section

universe u

namespace DartLean

/-! # `T_643` — right simple-injective ⟹ right mininjective

DaRT `LOG_000643`, side codes `3:107 ⟹ 3:179`; no citation in DaRT.  Right-handed reading
(side `3 ↦ .right`); the row is not symmetric, so the engine also applies the left mirror
`T_643_left`.  A map out of a minimal ideal has simple image, so simple-injectivity applies. -/

variable {R : Type u} [Ring R]

/-- **T_643**: right simple-injective ⟹ right mininjective. -/
@[dart_ring_theorem]
theorem T_643 : P_107.right R → P_179.right R := fun h =>
  MinInjKasch.P_179_left_of_P_107 (R := Rᵐᵒᵖ) h

/-- **T_643, mirror**: left simple-injective ⟹ left mininjective. -/
theorem T_643_left : P_107.left R → P_179.left R := MinInjKasch.P_179_left_of_P_107

end DartLean
