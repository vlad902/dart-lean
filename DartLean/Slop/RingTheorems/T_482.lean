module

public import DartLean.Slop.RingProperties.P_6.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000482`: *"ring is semiprimitive `<==>` has Jacobson radical $\{0\}$."* -/
@[dart_ring_theorem]
theorem T_482 : P_6 R ↔ Ring.jacobson R = ⊥ := Iff.rfl

end DartLean
