module

public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingTheorems.T_100969.SimpleMcCoyBezoutHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100969` — simple ∧ McCoy (left or right) ∧ Bezout (left or right) ⟹ domain

The four side combinations are `T_100969_rr` (right McCoy, right Bezout), its mirror `T_100969_ll`,
`T_100969_rl` (right McCoy, left Bezout) and its mirror `T_100969_lr`.

**Same-side proof** (`SimpleMcCoy.isDomain_of_isBezout_op`; this project's own argument, no
published source is known).  Let `R` be simple, right McCoy and right Bezout, and suppose `a b = 0`
with `a, b ≠ 0`.

1. `R` is prime, so `n = b s a ≠ 0` for some `s`, and `n² = 0`.
2. *Common annihilators* (`SimpleMcCoy.exists_common_rightAnn`): finitely many left zero-divisors
   have a common nonzero right annihilator (test right McCoy on `f = x₀(1 + Z)`, `g = (1 - Z)c` with
   `Z = ∑ a pⱼ xᵢ t^{d(i,j)}`, `Z² = 0`). With `1 = ∑ qⱼ x pⱼ` this gives, for every `x ≠ 0`, some
   `x p` with `r(x p) = 0`. So `y = n p₀` has `r(y) = 0` and `n y = 0`.
3. The elements whose right annihilator meets every nonzero `zR` form a two-sided ideal without
   `1`, so `n` is not one of them: some `z ≠ 0` has `zR ∩ r(n) = 0`.  Take `k = z p₁` with
   `r(k) = 0`.  Then `yR ∩ kR ⊆ r(n) ∩ zR = 0`.
4. Right Bezout: `yR + kR = wR`, `w = y a + k b`, `y = w α`, `k = w β`.  Comparing components in
   `yR ⊕ kR` and using `r(y) = r(k) = 0` gives `a α = 1 = b β` and `b α = 0`, so `α a` is an
   idempotent different from `0` and `1`.  This contradicts `T_569` (a simple ring with a
   nontrivial idempotent is not McCoy).

Only "every 2-generated right ideal is cyclic" is used from Bezout.

**Mixed-side proof** (`SimpleMcCoy.isDomain_of_isBezout`): let `R` be simple, right McCoy and
left Bezout. (1) `Z_ℓ` is additive and proper (`SimpleMcCoy.add_ne_one`, from
`exists_common_rightAnn`).
(2) `R` is left uniform: if `Rx ∩ Ry = 0` with `x, y ≠ 0`, left Bezout gives `Rx + Ry = Rw`,
`w = a x + b y`, `a x = s w`, so `(1 - s)(a x) = s (b y) = 0` and `1 = (1 - s) + s` would be a
sum of two left zero-divisors.  (3) Hence `{x : ∃ s ≠ 0, s x = 0}` is a two-sided ideal, so it is
`0`.  Only "every 2-generated left ideal is cyclic" is used.
-/

variable {R : Type u} [Ring R]

/-- *simple ∧ right McCoy ∧ right Bezout ⟹ domain*. -/
theorem T_100969_rr : P_3 R ∧ P_156.right R ∧ P_67.right R → P_8 R := fun ⟨h3, h156, h67⟩ =>
  haveI : IsSimpleRing R := h3
  haveI : IsBezout Rᵐᵒᵖ := h67
  SimpleMcCoy.isDomain_of_isBezout_op h156 this

/-- *simple ∧ left McCoy ∧ left Bezout ⟹ domain* (mirror of `T_100969_rr`). -/
theorem T_100969_ll : P_3 R ∧ P_156.left R ∧ P_67.left R → P_8 R := fun ⟨h3, h156, h67⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_8).mpr <|
    T_100969_rr ⟨(SymmetricRingProperty.symmetric_iff R P_3).mp h3,
      RingProperty.right_op_of_left R h156, RingProperty.right_op_of_left R h67⟩

/-- *simple ∧ right McCoy ∧ left Bezout ⟹ domain*. -/
theorem T_100969_rl : P_3 R ∧ P_156.right R ∧ P_67.left R → P_8 R := fun ⟨h3, h156, h67⟩ =>
  haveI : IsSimpleRing R := h3
  haveI : IsBezout R := h67
  SimpleMcCoy.isDomain_of_isBezout h156 this

/-- *simple ∧ left McCoy ∧ right Bezout ⟹ domain* (mirror of `T_100969_rl`). -/
theorem T_100969_lr : P_3 R ∧ P_156.left R ∧ P_67.right R → P_8 R := fun ⟨h3, h156, h67⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_8).mpr <|
    T_100969_rl ⟨(SymmetricRingProperty.symmetric_iff R P_3).mp h3,
      RingProperty.right_op_of_left R h156, h67⟩

/-- **T_100969** (DaRT side codes `0:3 ∧ 4:156 ∧ 4:67 ⟹ 0:8`): *simple ∧ McCoy (left or right) ∧
Bezout (left or right) ⟹ domain*. -/
@[dart_ring_theorem]
theorem T_100969 :
    P_3 R ∧ (P_156.left R ∨ P_156.right R) ∧ (P_67.left R ∨ P_67.right R) → P_8 R := by
  rintro ⟨h3, h156 | h156, h67 | h67⟩
  · exact T_100969_ll ⟨h3, h156, h67⟩
  · exact T_100969_lr ⟨h3, h156, h67⟩
  · exact T_100969_rl ⟨h3, h156, h67⟩
  · exact T_100969_rr ⟨h3, h156, h67⟩

end DartLean
