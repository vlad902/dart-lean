module

public import DartLean.RingProperties.P_32.Def
public import DartLean.RingProperties.P_40.Def

import Mathlib.Tactic.NoncommRing

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- Helper for `T_180`: in a semicommutative ring, an idempotent `e` satisfies `e * x * e = e * x`
and `e * x * e = x * e` for every `x`.

`e` idempotent gives `e * (1 - e) = 0` and `(1 - e) * e = 0`, and semicommutativity inserts an
arbitrary `x` into each: `e * x * (1 - e) = 0` and `(1 - e) * x * e = 0`. Expanding the two
identities gives the two claims.

Named with the `T_180` prefix so it cannot clash with the independently proved helpers of sibling
`LOG_*` theorem files that also unfold `P_32`. -/
theorem T_180_mul_self_of_semicommutative (h : P_32 R) {e : R} (he : e * e = e) (x : R) :
    e * x * e = e * x ∧ e * x * e = x * e := by
  have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h2 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have k1 : e * x * (1 - e) = 0 := h e (1 - e) h1 x
  have k2 : (1 - e) * x * e = 0 := h (1 - e) e h2 x
  constructor
  · have h3 : e * x - e * x * e = 0 := by rw [← k1]; noncomm_ring
    exact (sub_eq_zero.mp h3).symm
  · have h3 : x * e - e * x * e = 0 := by rw [← k2]; noncomm_ring
    exact (sub_eq_zero.mp h3).symm

/-- DART `LOG_000180` (variety 0): *"ring is semicommutative ===> ring is Abelian."*

`P_32` (semicommutative / SI / zero-insertive) is `∀ a b, a * b = 0 → ∀ x, a * x * b = 0`;
`P_40` ("Abelian" in the noncommutative-ring-theory sense) is `∀ e, IsIdempotentElem e →
∀ x, e * x = x * e`, i.e. every idempotent is central. Both are `SymmetricRingProperty`s, so
the statement is spelled `P_32 R → P_40 R` with no `.left`/`.right` decoration, matching DART's
`[symmetric]` marking of the rule.

Proof: for an idempotent `e`, both `e * (1 - e) = 0` and `(1 - e) * e = 0`. Semicommutativity
inserts an arbitrary `x` between the factors of each, yielding `e * x * e = e * x` from the
first and `e * x * e = x * e` from the second; chaining them gives `e * x = x * e`.

Only the `a = e`, `b = 1 - e` (and swapped) instances of semicommutativity are used. -/
@[dart_ring_theorem]
theorem T_180 : P_32 R → P_40 R := by
  dsimp [P_32, P_40]
  intro h e he x
  obtain ⟨h1, h2⟩ := T_180_mul_self_of_semicommutative h he.eq x
  rw [← h1, h2]

end DartLean
