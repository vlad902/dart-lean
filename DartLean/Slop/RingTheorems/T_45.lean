module

public import DartLean.RingProperties.P_13.Def
public import DartLean.Slop.RingProperties.P_14.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000045`: a unit regular ring is von Neumann regular.

`P_13` ("unit regular") asks that for every `x` there be a **unit** `u : Rˣ` with `x = x * u * x`;
`P_14` ("von Neumann regular") asks only for some element `y : R` with `x = x * y * x`. So the
implication is immediate: forget that the witness is invertible and take `y := ↑u`.

Both DART properties are recorded as `symmetric`, and both are `SymmetricRingProperty` here, so
no sidedness question arises (DART's rule uses side `0` on both `ring_deduced` calls). -/
@[dart_ring_theorem]
theorem T_45 : P_13 R → P_14 R := by
  dsimp [P_13, P_14]
  intro h x
  obtain ⟨u, hu⟩ := h x
  exact ⟨(u : R), hu⟩

end DartLean
