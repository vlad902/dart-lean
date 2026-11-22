module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.RingTheorems.T_490

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000489`: *"ring is semisimple `<==>` has Right socle $R$."*

The right socle is `socle Rᵐᵒᵖ` (the left socle of the opposite ring). -/
@[dart_ring_theorem]
theorem T_489 : P_5 R ↔ Ring.socle Rᵐᵒᵖ = ⊤ :=
  (SymmetricRingProperty.symmetric_iff' R P_5).trans (T_490 (R := Rᵐᵒᵖ))

end DartLean
