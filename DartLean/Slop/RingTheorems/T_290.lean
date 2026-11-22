module

public import DartLean.RingProperties.P_55.Def
public import DartLean.RingProperties.P_57.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000290`: "ring is algebraically closed field ===> ring is quadratically closed
field".

Both `P_55` and `P_57` are built with `SymmetricRingProperty.ofFieldProperty`, so both bundle the
same `IsField R` witness; that half transports verbatim. The content is that in an
algebraically closed field every element is a square, which is exactly
Mathlib's `IsAlgClosed.exists_eq_mul_self : ∃ z, x = z * z` (a root of `X ^ 2 - C x`) — even the
orientation `x = y * y` matches `P_57` verbatim. -/
@[dart_ring_theorem]
theorem T_290 : P_55 R → P_57 R := by
  dsimp [P_55, P_57]
  rintro ⟨hi, halg⟩
  refine ⟨hi, ?_⟩
  let := hi.toField
  exact fun x ↦ IsAlgClosed.isSquare x

end DartLean
