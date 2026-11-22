module

public import DartLean.Slop.RingTheorems.T_101037.FIInjectiveCountable

@[expose] public section

universe u

namespace DartLean

/-! # `T_101037` — a countable prime left FI-injective ring has finite left uniform dimension

**Proof** (`FIInjectiveCountable.P_85_left_of_countable_of_prime_of_P_108_left`).  Let `(L n)` be an
independent family of nonzero left ideals.  Pick `0 ≠ g ∈ L 0` and, for `n ≥ 1`, `0 ≠ yₙ ∈ L n`;
primeness gives `r` with `yₙ r g ≠ 0`, so `tₙ = r g ∈ R g` has `yₙ tₙ ≠ 0`.  For `B ⊆ ℕ` the left
linear map on `T = R g ⊕ ⨁_{n ≥ 1} L n` that is the identity on `R g`, `z ↦ z tₙ` on `L n` for
`n - 1 ∈ B` and `0` otherwise has range `R g`, finitely generated.  Left FI-injectivity extends it
to right multiplication by some `m_B`, and `yₙ m_B ≠ 0` iff `n - 1 ∈ B`, so `B ↦ m_B` embeds
`Set ℕ` into the countable `R`, a contradiction.

It covers simple rings, which are prime (`FIInjectiveCountable.P_9_of_isSimpleRing`).  No literature citation is known; the argument is this
project's.
-/

variable {R : Type u} [Ring R]

/-- **T_101037** (side codes `0 ∧ 0 ∧ 2 ⟹ 2`): *countable ∧ prime ∧ left FI-injective ⟹ left finite
uniform dimension*. -/
@[dart_ring_theorem]
theorem T_101037 : P_149 R ∧ P_9 R ∧ P_108.left R → P_85.left R := fun ⟨hc, hp, hm⟩ =>
  have : Countable R := hc
  FIInjectiveCountable.P_85_left_of_countable_of_prime_of_P_108_left hp hm

/-- Mirror of **T_101037** (side codes `0 ∧ 0 ∧ 3 ⟹ 3`). -/
theorem T_101037_right : P_149 R ∧ P_9 R ∧ P_108.right R → P_85.right R := fun ⟨hc, hp, hm⟩ =>
  have : Countable R := hc
  FIInjectiveCountable.P_85_right_of_countable_of_prime_of_P_108_right hp hm

end DartLean
