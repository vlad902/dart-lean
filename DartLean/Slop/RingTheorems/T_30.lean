module

public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_38.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000030`: prime ⟹ directly irreducible.

`P_9 R` (prime, elementwise) says `∀ a b, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0`, and
`P_38 R` (directly irreducible) says every central idempotent is `0` or `1`.

Given a central idempotent `e`, centrality plus `e * e = e` give `e * r * e = r * e * e =
r * e = e * r` for every `r`, hence `e * r * (1 - e) = e * r - e * r * e = 0`. Primeness
applied to the pair `(e, 1 - e)` then yields `e = 0` or `1 - e = 0`, i.e. `e = 1`. This is
the standard argument that a prime ring has no nontrivial central idempotents (equivalently,
no nontrivial direct product decomposition): a decomposition `R ≅ A × B` with both factors
nonzero would give ideals with zero product.

Both properties are `SymmetricRingProperty`, so there is no sidedness caveat. -/
@[dart_ring_theorem]
theorem T_30 : P_9 R → P_38 R := by
  dsimp [P_9, P_38]
  intro h e he hc
  have key : ∀ r : R, e * r * (1 - e) = 0 := by
    intro r
    have hcr : e * r * e = e * r := by
      rw [hc r, mul_assoc, he.eq, ← hc r]
    rw [mul_sub, mul_one, hcr, sub_self]
  rcases h e (1 - e) key with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (eq_of_sub_eq_zero h1).symm

end DartLean
