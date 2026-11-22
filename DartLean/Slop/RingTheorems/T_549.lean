module

public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000549`: *"ring is not nonzero socle on the left `===>` has Left socle $\{0\}$."* -/
@[dart_ring_theorem]
theorem T_549 : ¬ P_100.left R → Ring.socle R = ⊥ :=
  not_not.mp

end DartLean
