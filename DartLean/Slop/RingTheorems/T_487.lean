module

public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000487`: *"ring is nonsingular on the left `<==>` has Left singular ideal
$\{0\}$."* -/
@[dart_ring_theorem]
theorem T_487 : P_73.left R ↔ singularIdeal R = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot

end DartLean
