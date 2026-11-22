module

public import DartLean.Slop.Injectivity.InjectivityRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_100414` — a strongly regular ring is FI-injective on both sides

**Citation:** none (no published source identified; own proof).  The statement is exactly the entry's.

Proof (`InjectivityRules.P_108_left_of_P_12`): for `f : T → R` with `f(T)` finitely generated,
`f(T) = R e` with `e` a central idempotent; pick `t₀ ∈ T` with `f t₀ = e` and an idempotent `g`
with `R t₀ = R g`.  Then `g ∈ T`, `e = g e`, and `f t = t · (e f(g))` for all `t ∈ T`. -/

variable {R : Type u} [Ring R]

/-- **T_100414**: a strongly regular ring is FI-injective on the left and on the right. -/
@[dart_ring_theorem]
theorem T_100414 : P_12 R → P_108.left R ∧ P_108.right R := fun h =>
  ⟨InjectivityRules.P_108_left_of_P_12 h, InjectivityRules.P_108_left_of_P_12 (P_12.symmetric h)⟩

end DartLean
