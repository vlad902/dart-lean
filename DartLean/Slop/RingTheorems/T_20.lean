module

public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_70.Def

import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000020`: "ring is semisimple ⟹ ring is hereditary on the left and right".

`P_5` (semisimple) is a `SymmetricRingProperty`, so the left-handed statement proved here also
gives the right-handed conclusion `P_70.right R` by instantiating at `R := Rᵐᵒᵖ`
(`P_5 Rᵐᵒᵖ` follows from `P_5 R` by `SymmetricRingProperty.symmetric`). -/
@[dart_ring_theorem]
theorem T_20 : P_5 R → P_70.left R ∧ P_70.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_5, P_70]
  intro h I
  exact Module.projective_of_isSemisimpleRing R I

end DartLean
