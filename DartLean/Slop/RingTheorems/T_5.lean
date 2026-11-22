module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_42.Def

public import Mathlib.LinearAlgebra.Matrix.SemiringInverse

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Commutative ⟹ stably finite: `instIsStablyFiniteRingOfCommSemiring` applies once we build a
`CommRing R` instance out of the commutativity witness. -/
@[dart_ring_theorem]
theorem T_5 : P_1 R → P_42 R := by
  dsimp [P_1, P_42]
  intro h
  let : CommRing R := IsMulCommutative.instCommRing
  infer_instance

end DartLean
