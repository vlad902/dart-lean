module

public import DartLean.RingProperties.P_2.Def
public import DartLean.RingProperties.P_65.Def

@[expose] public section

namespace DartLean

variable {R : Type u} [Ring R]


/-- DART's `LOG_000017`: a division ring is a left and right principal ideal domain.

`IsDivisionRing.toDivisionRing` gives a `DivisionRing R` structure on the ambient ring, and both
halves are then Mathlib instances: `DivisionRing.isDomain`, and `IsPrincipalIdealRing` via
`IsSimpleModule R R` → `IsSemisimpleRing R` → `IsPrincipalIdealRing R`. -/
@[dart_ring_theorem]
theorem T_17 : P_2 R → P_65.left R ∧ P_65.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_2, P_65]
  intro h
  let _ := h.toDivisionRing
  exact ⟨inferInstance, inferInstance⟩

end DartLean
