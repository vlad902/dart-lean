module

public import DartLean.Slop.Rings.R_196.Basic
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

namespace DartLean

open R_196 TrivSqZeroExt MulOpposite

/-- `PROP_000083` for `RING_000196`, **left** reading (`y x = 0 → y = 0` implies `x` a unit):
if the `F`-part `f` of `x` is not a unit, `(φ f)⁻¹ ∉ W` gives a nonzero `m` with `m f = 0` in
`D/W`, and `inr m · x = 0`. -/
@[dart_ring_property]
theorem P_83_left_R_196 (prm : R_196.Param) : P_83.left (R_196 prm) := by
  change ∀ x : T prm, (∀ y : T prm, y * x = 0 → y = 0) → IsUnit x
  exact fun _ h => isUnit_of_forall_mul_eq_zero h

/-- `PROP_000083` for `RING_000196`, **right**: the mirror argument, with `f · (φ f)⁻¹ = 1`. -/
@[dart_ring_property]
theorem P_83_right_R_196 (prm : R_196.Param) : P_83.right (R_196 prm) := by
  change ∀ x : (T prm)ᵐᵒᵖ, (∀ y : (T prm)ᵐᵒᵖ, y * x = 0 → y = 0) → IsUnit x
  intro x h
  obtain ⟨x, rfl⟩ : ∃ z : T prm, x = op z := ⟨x.unop, rfl⟩
  refine isUnit_op.mpr (isUnit_of_forall_mul_eq_zero' fun y hy => ?_)
  have := h (op y) (unop_injective (by simpa using hy))
  simpa using congrArg unop this

end DartLean
