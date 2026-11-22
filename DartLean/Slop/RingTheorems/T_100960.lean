module

public import DartLean.RingProperties.P_2.Def
public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.Annihilators.SimpleMcCoyHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100960` — simple ∧ left McCoy ∧ left co-Hopfian ⟹ division ring

**Citation.**  None: this project's own elementary proof.  It is the co-Hopfian special case of Herstein's 1961 question whether a simple
McCoy ring is a domain.

**Proof.**  Let `Z_r = {x : l(x) ≠ 0}` (`SimpleMcCoy.RZ`).
1. `Z_r` is closed under addition: in a simple left McCoy ring two right zero-divisors have a
   common nonzero left annihilator (`SimpleMcCoy.exists_common_left_ann`:
   with `1 = ∑ pⱼ (a x) qⱼ` and `Z = ∑ y pⱼ a Xʲ⁺¹`, `Z² = 0`, the pair `c (1 - Z)`, `(1 + Z) x`
   multiplies to `0`).  It is trivially closed under right multiplication.
2. Left co-Hopfian (`l(x) = 0 ⟹ x` unit) makes `R ∖ Z_r` the unit group.  If `z ∈ Z_r` and `s z`
   were a unit `u`, then `v = u⁻¹ s` has `v z = 1`; `v ∈ Z_r` would put `1 = v z ∈ Z_r`, so `v`
   is a unit and `z = v⁻¹` is a unit, contradicting `z ∈ Z_r`.  So `R Z_r ⊆ Z_r`.
3. Hence `Z_r` is a proper two-sided ideal, so `Z_r = 0` by simplicity: every nonzero element has
   zero left annihilator, hence is a unit.
-/

variable {R : Type u} [Ring R]

/-- **T_100960.** Simple ∧ McCoy (left) ∧ co-Hopfian (left) ⟹ division ring. -/
@[dart_ring_theorem]
theorem T_100960 : P_3 R ∧ P_156.left R ∧ P_83.left R → P_2 R := fun ⟨hs, hm, h83⟩ =>
  SimpleMcCoy.isDivisionRing_of_P_83_left hs hm h83

/-- Mirror of `T_100960`: simple ∧ McCoy (right) ∧ co-Hopfian (right) ⟹ division ring. -/
theorem T_100960_right : P_3 R ∧ P_156.right R ∧ P_83.right R → P_2 R := fun ⟨hs, hm, h83⟩ =>
  (P_2.symmetric_iff' R).mpr (T_100960 (R := Rᵐᵒᵖ) ⟨(P_3.symmetric_iff' R).mp hs, hm, h83⟩)

end DartLean
