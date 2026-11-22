module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_54.Def

import Mathlib.RingTheory.LittleWedderburn

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_260 : P_8 R ∧ P_43 R ↔ P_54 R ∧ P_43 R := by
  dsimp [P_8, P_43, P_54]
  constructor
  · rintro ⟨hdom, hfin⟩
    have := hdom
    have := hfin
    exact ⟨Finite.isDomain_to_isField R, hfin⟩
  · rintro ⟨hfield, hfin⟩
    let : Field R := hfield.toField
    exact ⟨inferInstance, hfin⟩

end DartLean
