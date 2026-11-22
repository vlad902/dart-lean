module

public import DartLean.Slop.Injectivity.SemiprimeCentralMinimalHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100604` — semiprime ∧ quasi-duo (L) ⟹ simple-injective (L) ∧ (R)

**Proof** (`SemiprimeCentralMinimal.P_107_of_P_11_of_P_96_left`).  Let `R e` be a minimal left
ideal, `e² = e` (Brauer).  `x = (1 - e) r e` has `x² = 0`, so `x ∈ J(R)` (Yu: in a left quasi-duo
ring every nilpotent lies in `J`).  `R x ⊆ R e`, and `R x = R e` would put `e ∈ J`, impossible; so
`x = 0`.  Semiprimeness then kills `e r (1 - e)` (its `y R y` vanishes), so `e` is central.  For
`f : T → R` with simple image `R e`, `f t = f (t e)`: either `T e = 0` and `f = 0`, or `e ∈ T` and
`f` is right multiplication by `f e`.  The right side follows because in a semiprime ring a minimal
right ideal `g R` gives the minimal left ideal `R g`.

"Semiprime" cannot be dropped: `k[x,y]/(x,y)²` is commutative but not simple-injective.

**Citation.**  None (cf. Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003, whose Example
6.5 needs all idempotents central); this project's own proof. -/

variable {R : Type u} [Ring R]

/-- **T_100604** (`0:11 ∧ 2:96 ⟹ 3:107 ∧ 2:107`): *a semiprime left quasi-duo ring is
simple-injective on both sides.* -/
@[dart_ring_theorem]
theorem T_100604 : P_11 R ∧ P_96.left R → P_107.right R ∧ P_107.left R := by
  rintro ⟨h11, h96⟩
  exact (SemiprimeCentralMinimal.P_107_of_P_11_of_P_96_left h11 h96).symm

/-- **T_100604, mirror** (`0:11 ∧ 3:96 ⟹ 3:107 ∧ 2:107`). -/
theorem T_100604_right : P_11 R ∧ P_96.right R → P_107.right R ∧ P_107.left R := by
  rintro ⟨h11, h96⟩
  obtain ⟨hl, hr⟩ := SemiprimeCentralMinimal.P_107_of_P_11_of_P_96_left (R := Rᵐᵒᵖ)
    (P_11.symmetric h11) h96
  exact ⟨hl, (RingProperty.left_iff_right_op R).mpr hr⟩

end DartLean
