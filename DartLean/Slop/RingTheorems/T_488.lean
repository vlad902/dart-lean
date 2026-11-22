module

public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingTheorems.T_487

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000488`: *"ring is nonsingular on the right `<==>` has Right singular ideal
$\{0\}$."*

The right singular ideal is `singularIdeal Rᵐᵒᵖ` (the left singular ideal of the opposite ring),
matching `P_73.right R := P_73.left Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T_488 : P_73.right R ↔ singularIdeal Rᵐᵒᵖ = ⊥ :=
  T_487 (R := Rᵐᵒᵖ)

end DartLean
