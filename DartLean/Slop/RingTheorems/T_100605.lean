module

public import DartLean.Slop.Injectivity.SemiprimeCentralMinimalHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100605` — semiprime ∧ NI ⟹ simple-injective (L) ∧ (R)

**Proof** (`SemiprimeCentralMinimal.P_107_of_P_11_of_P_33`).  As for `T_100604`, with the
nilpotent ideal replacing `J(R)`: for a minimal left ideal `R e`, `e² = e`, the element
`x = (1 - e) r e` has `x² = 0`; `R x = R e` would make `e = s x` nilpotent (NI), hence `0`; so
`x = 0`, semiprimeness makes `e` central, and every map `T → R` with simple image `R e` is right
multiplication by `f e` (or `0`).  Both sides, since the hypotheses are left-right symmetric and a
minimal right ideal `g R` of a semiprime ring gives the minimal left ideal `R g`.

Independent of T_100604: `[[ℤ_(p), ℤ_(p)], [pℤ_(p), ℤ_(p)]]` is semiprime and quasi-duo but not NI;
the Weyl algebra `A₁(ℚ)` is a semiprime NI domain that is not quasi-duo.

**Citation.**  None; this project's own proof. -/

variable {R : Type u} [Ring R]

/-- **T_100605** (`0:11 ∧ 0:33 ⟹ 3:107 ∧ 2:107`): *a semiprime NI ring is simple-injective on both
sides.* -/
@[dart_ring_theorem]
theorem T_100605 : P_11 R ∧ P_33 R → P_107.right R ∧ P_107.left R := by
  rintro ⟨h11, h33⟩
  exact (SemiprimeCentralMinimal.P_107_of_P_11_of_P_33 h11 h33).symm

end DartLean
