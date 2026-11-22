module

public import DartLean.RingProperties.P_162.Def
public import DartLean.Slop.RingProperties.P_163.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000496`: "ring is involutive ===> ring is anti-automorphic".

`P_163` ("involutive") is `Nonempty (StarRing R)` — an anti-automorphism of order 2 exists —
and `P_162` ("anti-automorphic") is `Nonempty (R ≃+* Rᵐᵒᵖ)` — some anti-automorphism exists.
Both are `SymmetricRingProperty`s, so the statement needs no sidedness.

The proof is Mathlib's `starRingEquiv : R ≃+* Rᵐᵒᵖ`, which packages the star involution of a
`StarRing` as exactly such an anti-automorphism. -/
@[dart_ring_theorem]
theorem T_496 : P_163 R → P_162 R := by
  dsimp [P_162, P_163]
  rintro ⟨sr⟩
  let := sr
  exact ⟨starRingEquiv⟩

end DartLean
