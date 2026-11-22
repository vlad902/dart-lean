module

public import DartLean.Slop.Annihilators.AbelianHelpers
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100575` — left nonsingular ∧ Abelian ⟹ left simple-injective

**Source.**  W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts in
Math. 158, CUP 2003, Example 6.5 (p. 133): a right universally mininjective ring (`K² ≠ 0` for every
simple right ideal `K`, Theorem 2.36) with all idempotents central is right simple-injective;
mirrored to the left here.  The only addition is the standard step "left nonsingular ⟹ every
minimal left ideal is `Re` with `e² = e`" (so `L² ≠ 0`): for `0 ≠ y ∈ L`, `l(y)` is not essential.

**Proof** (`P_107_left_of_isLeftNonsingular_of_P_40` in `DartLean/Slop/Annihilators/AbelianHelpers.lean`).
Let `f : T → R` have simple image `L ∋ y ≠ 0`, so `L = R y`.  Some `c ≠ 0` has
`Rc ∩ l(y) = 0`; then `y = s c y`, and `e = s c` is idempotent (`(e² - e) y = 0`, `e² - e ∈ Rc`),
hence central, with `L = Le`.  So `f t = e f t = f (t e)`.  If `T e = 0` then `f = 0`.  Otherwise
`t e ≠ 0` gives `y = u t y`, so `e - u t e ∈ Rc ∩ l(y) = 0` and `e ∈ T`; then `f t = t f(e)`.
-/

variable {R : Type u} [Ring R]

/-- **T_100575** (matching `T_100575/LOG.yaml`, side codes `2:73 ∧ 0:40 ⟹ 2:107`):
*left nonsingular ∧ Abelian ⟹ left simple-injective.* -/
@[dart_ring_theorem]
theorem T_100575 : P_73.left R ∧ P_40 R → P_107.left R :=
  fun ⟨h73, h40⟩ => P_107_left_of_isLeftNonsingular_of_P_40 h73 h40

/-- **T_100575, mirror** (`3:73 ∧ 0:40 ⟹ 3:107`):
*right nonsingular ∧ Abelian ⟹ right simple-injective.* -/
theorem T_100575_right : P_73.right R ∧ P_40 R → P_107.right R :=
  fun ⟨h73, h40⟩ => T_100575 (R := Rᵐᵒᵖ) ⟨h73, P_40.symmetric h40⟩

end DartLean
