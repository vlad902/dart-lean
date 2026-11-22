module

public import DartLean.RingProperties.P_32.Def
public import DartLean.RingProperties.P_35.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000179`: *"ring is reversible ⟹ ring is semicommutative"*.

`P_35` is reversibility, `a * b = 0 → b * a = 0`, and `P_32` is semicommutativity (the SI /
zero-insertive condition), `a * b = 0 → ∀ x, a * x * b = 0`.

The implication is a two-step application of reversibility. Given `a * b = 0`, reversibility gives
`b * a = 0`, hence `b * (a * x) = (b * a) * x = 0` for any `x`; applying reversibility once more to
the pair `(b, a * x)` yields `(a * x) * b = 0`, which is exactly `a * x * b = 0`.

Only associativity and `0 * x = 0` are used — no identity element, no commutativity, and no
finiteness. Both `P_32` and `P_35` are `SymmetricRingProperty`s, matching DART's `symmetric: true` marking
on this rule (and its `side` code `0` on both the hypothesis and the conclusion), so no separate
right-handed variant is required. -/
@[dart_ring_theorem]
theorem T_179 : P_35 R → P_32 R := by
  dsimp [P_32, P_35]
  intro h a b hab x
  have hba : b * a = 0 := h a b hab
  have hbax : b * (a * x) = 0 := by rw [← mul_assoc, hba, zero_mul]
  exact h b (a * x) hbax

end DartLean
