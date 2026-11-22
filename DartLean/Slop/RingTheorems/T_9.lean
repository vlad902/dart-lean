module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_64.Def

public import Mathlib.RingTheory.HopkinsLevitzki

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Artinian ⟹ Noetherian: Hopkins–Levitzki, `Mathlib.RingTheory.HopkinsLevitzki`. -/
@[dart_ring_theorem]
theorem T_9 : P_63.left R → P_64.left R := by
  dsimp [P_63, P_64]
  intro h
  infer_instance

end DartLean
