module

public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingTheorems.T_100966.SimpleMcCoyOreHelpers
public import DartLean.Slop.RingProperties.P_94.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100966` — simple ∧ McCoy (both sides) ∧ right Ore ⟹ domain

It contains "simple ∧ Armendariz ∧ Ore ⟹ domain", the Ore case of Herstein's 1961 question whether a
simple McCoy ring is a domain.

**Citation.**  None: this project's own proof.  The polynomial normalisation over the quotient ring is the one in C. Huh, Y. Lee,
A. Smoktunowicz, *Armendariz rings and semicommutative rings*, Comm. Algebra 30 (2002) 751–761,
proof of Theorem 12.

**Proof** (stated for left Ore; the DaRT row is the mirror, via `Rᵐᵒᵖ`).  Let `Q = (R⁰)⁻¹R` be
the classical left quotient ring.
1. `Q` is simple (a nonzero ideal contains a nonzero numerator `r`, and `1 ∈ RrR`), and McCoy on
   both sides: polynomials over `Q` have common left denominators, so `f g = 0` over `Q` reduces
   to `f₂ g₁ = 0` over `R`, and the McCoy witnesses of `R` transport back.
2. Regular elements of `Q` are units (if `s q = a` is regular, `a` is regular in `R`).
3. In `Q` (`SimpleMcCoy.isDomain_of_forall_isUnit`): `Z_ℓ` and `Z_r` are additive (both sides),
   `Q` is Dedekind finite (`T_569_core`: no nontrivial idempotents). For `0 ≠ x ∈ Z_ℓ` no `x s` is a
   unit, so `xQ ⊆ Z_ℓ ∪ Z_r`, hence `xQ ⊆ Z_ℓ` (impossible, `1 ∈ QxQ`) or `xQ ⊆ Z_r`; so `Z_ℓ ⊆
   Z_r`, and symmetrically. `Z_ℓ = Z_r` is a proper two-sided ideal, hence `0`: `Q` is a domain.
4. `R ⊆ Q` is a domain.
-/

variable {R : Type u} [Ring R]

/-- Mirror of `T_100966`: simple ∧ McCoy (both sides) ∧ left Ore ⟹ domain. -/
theorem T_100966_left : P_3 R ∧ P_156.left R ∧ P_156.right R ∧ P_94.left R → P_8 R :=
  fun ⟨hs, hl, hr, ⟨_⟩⟩ => SimpleMcCoy.isDomain_of_oreSet hs hl hr

/-- **T_100966.** Simple ∧ McCoy (left) ∧ McCoy (right) ∧ Ore (right) ⟹ domain. -/
@[dart_ring_theorem]
theorem T_100966 : P_3 R ∧ P_156.left R ∧ P_156.right R ∧ P_94.right R → P_8 R :=
  fun ⟨hs, hl, hr, h94⟩ => (P_8.symmetric_iff' R).mpr
    (T_100966_left (R := Rᵐᵒᵖ) ⟨(P_3.symmetric_iff' R).mp hs, hr,
      (RingProperty.left_iff_right_op R).mp hl, h94⟩)

end DartLean
