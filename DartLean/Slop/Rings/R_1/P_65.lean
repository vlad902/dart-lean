module

public import DartLean.RingProperties.P_65.Def
public import DartLean.Rings.R_1.Def
public import Mathlib.Algebra.EuclideanDomain.Int

@[expose] public section

namespace DartLean

/-- `PROP_000065` (domain and PID) holds for `RING_000001` on the left. -/
@[dart_ring_property]
theorem P_65_left_R_1 : P_65.left R_1 := by
  dsimp [P_65, R_1, RingProperty.left]
  exact ⟨inferInstance, inferInstance⟩

/-- `PROP_000065` (domain and PID) holds for `RING_000001` on the right, transported from the
left via `R_1 ≃+* R_1ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem P_65_right_R_1 : P_65.right R_1 :=
  P_65.well_defined (RingEquiv.toOpposite R_1) P_65_left_R_1

end DartLean
