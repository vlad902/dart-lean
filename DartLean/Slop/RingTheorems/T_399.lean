module

public import DartLean.RingProperties.P_151.Def
public import DartLean.RingProperties.P_152.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000399`: "ring is Boolean ===> ring is periodic".

`P_152` (Boolean) says every element is idempotent, `a * a = a`; `P_151` (periodic) says every
element satisfies `x ^ n = x` for some `n > 1`. Taking `n := 2` for every `x` turns the first
into the second directly, so the proof is just `pow_two` plus the idempotency hypothesis.

No commutativity is used, even though Boolean rings are automatically commutative. -/
@[dart_ring_theorem]
theorem T_399 : P_152 R → P_151 R := by
  dsimp [P_152, P_151]
  intro h x
  exact ⟨2, Nat.one_lt_two, by rw [pow_two]; exact h x⟩

end DartLean
