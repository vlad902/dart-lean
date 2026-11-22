module

public import DartLean.RingProperties.P_35.Def
public import DartLean.RingProperties.P_36.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000178`: *"ring is symmetric ⟹ ring is reversible"*.

`P_36` is Lambek's symmetric condition `a * b * c = 0 → a * c * b = 0`, and `P_35` is reversibility
`a * b = 0 → b * a = 0`.

The implication is a one-step definitional weakening: instantiate the symmetric condition at the
triple `(1, a, b)`, so that `1 * a * b = 0` gives `1 * b * a = 0`, i.e. `a * b = 0 → b * a = 0`.

This uses the identity element (it is the only place the `Ring` structure is used beyond the
multiplication), so it is genuinely a statement about unital rings; for a non-unital rng the
argument does not go through as written. Both `P_35` and `P_36` are `SymmetricRingProperty`s, matching DART's
`[symmetric]` marking on this rule, so no separate right-handed variant is required. -/
@[dart_ring_theorem]
theorem T_178 : P_36 R → P_35 R := by
  dsimp [P_35, P_36]
  intro h a b hab
  have h1 : (1 : R) * a * b = 0 := by simpa using hab
  simpa using h 1 a b h1

end DartLean
