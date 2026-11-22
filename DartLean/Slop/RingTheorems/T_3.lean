module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_40.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000003`: "ring is commutative ⟹ ring is Abelian".

Here "Abelian" is the noncommutative-ring-theory sense of `P_40` (every idempotent is central),
not "abelian group". In a commutative ring *every* element is central, so in particular every
idempotent is, and the idempotence hypothesis is not even needed. -/
@[dart_ring_theorem]
theorem T_3 : P_1 R → P_40 R := by
  dsimp [P_1, P_40]
  intro h e _ x
  exact mul_comm' e x

end DartLean
