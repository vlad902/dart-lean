module

public import DartLean.Slop.Annihilators.McCoyMinimalIdempotent

@[expose] public section

universe u

namespace DartLean

/-! # `T_100918` — nonsingular ∧ McCoy ⟹ simple-injective (same side)

**Proof** (`McCoyMinIdem.P_107_left`).  Elementary; a search of the held McCoy literature found no
source, so this is the project's own argument.
1. In a left McCoy ring an idempotent `e` with `R e` a minimal left ideal is central:
   for `u = e r (1 - e) ≠ 0`, `f = e + u t`, `g = (1 - e) - u t` multiply to `0`, and a nonzero
   `ρ` with `ρ g = 0` lies in `R e` and kills `u`, so `R ρ = R e ∋ e` gives `u = e u = 0`; then
   `(1 - e) r e ≠ 0` would generate `R e ∋ e = s (1 - e) r e`, so `e = e e = (e s (1 - e)) r e = 0`.
2. In a left nonsingular ring a minimal left ideal `L ∋ y ≠ 0` has an idempotent `e`
   with `R e` minimal and `e y = y` (`l(y)` is not essential).
3. For `f : T → R` with simple image `L`, `e` is central, so `L = R y = R e`,
   `f t = f (t e)`, and either `T e = 0` (`f = 0`) or `e ∈ T` and `f t = t f(e)`.
-/

variable {R : Type u} [Ring R]

/-- **T_100918** (matching `T_100918/LOG.yaml`, side codes `2:73 ∧ 2:156 ⟹ 2:107`):
*left nonsingular ∧ left McCoy ⟹ left simple-injective.* -/
@[dart_ring_theorem]
theorem T_100918 : P_73.left R ∧ P_156.left R → P_107.left R :=
  fun ⟨h73, h156⟩ => McCoyMinIdem.P_107_left h73 h156

/-- **T_100918, mirror** (`3:73 ∧ 3:156 ⟹ 3:107`). -/
theorem T_100918_right : P_73.right R ∧ P_156.right R → P_107.right R :=
  fun ⟨h73, h156⟩ => T_100918 (R := Rᵐᵒᵖ) ⟨h73, h156⟩

end DartLean
