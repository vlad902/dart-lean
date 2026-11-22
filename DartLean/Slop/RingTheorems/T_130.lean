module

public import DartLean.Slop.RingProperties.P_49.Def
public import DartLean.Slop.RingProperties.P_22.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000130`: "ring is Zorn `<==>` ring is `I_0` AND ring is nil radical".

`P_49` ("Zorn") is *defined* in this repo as the conjunction of `P_48` (`I_0`, semipotent) and the
nil-ness of the Jacobson radical, and `P_22` ("nil radical") is exactly that second conjunct, so
the equivalence holds by definition. -/
@[dart_ring_theorem]
theorem T_130 : P_49 R ↔ P_48 R ∧ P_22 R := by
  dsimp [P_49, P_48, P_22]
  exact Iff.rfl

end DartLean
