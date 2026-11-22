module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_36.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000004`: "ring is commutative ===> ring is symmetric".

A commutative ring is symmetric in Lambek's sense: `a * b * c = 0` gives `a * c * b = 0`
immediately, since `c * b = b * c`. -/
@[dart_ring_theorem]
theorem T_4 : P_1 R → P_36 R := by
  dsimp [P_1, P_36]
  intro _ a b c habc
  rwa [mul_assoc, mul_comm' c b, ← mul_assoc]

end DartLean
