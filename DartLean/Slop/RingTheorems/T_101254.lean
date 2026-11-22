module

public import DartLean.RingProperties.P_40.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Annihilators.BezoutCommutativityHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101254` — Bezout (L) ∧ McCoy (L) ∧ co-Hopfian (L) ⟹ Abelian

**Proof.**  Let `e` be an idempotent and suppose `0 ≠ m = e x (1 - e)`.

1. *McCoy fixed point* (`BezoutCommutativityHelpers.eq_zero_of_mccoy`): in a left McCoy ring, if
   `e a = a`, `a e = 0`, `e b = 0`, `p e = p` and `p a b = p`, then `p = 0`.  Otherwise
   `F = p t - p a` and `G = (1 - b a) + (a + b) t + b a t²` are nonzero with `F G = 0`, while
   `r G = 0` forces `r (1 - b a) = r b a = 0`, i.e. `r = 0`.
2. *Bezout normal form*: write `R e + R m = R d`, `β = d e`, `d (1 - e) = ρ m` (`ρ ∈ R e`),
   `s, s' ∈ e R` with `s d = e`, `s' d = m`.  Then `s β = e`, `s ρ m = 0`, `s' ρ m = m`,
   `g = β s` is idempotent, and `a = s' (1 - g)`, `b = (1 - g) ρ` satisfy `a b m = m`.
3. `z = 1 - a b` satisfies `z m = 0`, so `z` is not a unit.  But `y z = 0` gives `y = y a b = y e`,
   and step 1 at `g` with `p = y s`, `β a`, `b s` gives `y s = 0`, so `y = y s β = 0`: `z` has zero
   left annihilator, contradicting left co-Hopfian (`P_83`: zero left annihilator ⟹ unit).

So `e R (1 - e) = 0` for every idempotent `e`; applied to `1 - e` too, `e` is central.

Every hypothesis is used on the left (DaRT side `2`): `R e + R m` is a left ideal, McCoy gives a
left annihilator `r G = 0`, co-Hopfian concerns left annihilators.  The mirror
`T_101254_mirror` (all three on the right) follows by passing to `Rᵐᵒᵖ`.

Citation: none; the proof is this project's own.
-/

variable {R : Type u} [Ring R]

/-- **T_101254** (side codes `2:67 ∧ 2:156 ∧ 2:83 ⟹ 0:40`): *left Bezout ∧ left McCoy ∧ left
co-Hopfian ⟹ Abelian.* -/
@[dart_ring_theorem]
theorem T_101254 : P_67.left R ∧ P_156.left R ∧ P_83.left R → P_40 R := by
  rintro ⟨h67, h156, h83⟩
  have : IsBezout R := h67
  exact BezoutCommutativityHelpers.abelian_of_bezout_mccoy_coHopfian h156 h83

/-- Mirror of `T_101254`: *right Bezout ∧ right McCoy ∧ right co-Hopfian ⟹ Abelian.* -/
theorem T_101254_mirror : P_67.right R ∧ P_156.right R ∧ P_83.right R → P_40 R := by
  rintro ⟨h67, h156, h83⟩
  exact (SymmetricRingProperty.symmetric_iff R P_40).mpr (T_101254 (R := Rᵐᵒᵖ) ⟨h67, h156, h83⟩)

end DartLean
