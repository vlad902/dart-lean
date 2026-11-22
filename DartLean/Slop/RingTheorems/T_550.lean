module

public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingTheorems.T_549

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000550`: *"ring is not nonzero socle on the right `===>` has Right socle
$\{0\}$."*

The right socle is `socle Rᵐᵒᵖ` (the left socle of the opposite ring), matching
`P_100.right R := P_100.left Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T_550 : ¬ P_100.right R → Ring.socle Rᵐᵒᵖ = ⊥ :=
  T_549 (R := Rᵐᵒᵖ)

end DartLean
