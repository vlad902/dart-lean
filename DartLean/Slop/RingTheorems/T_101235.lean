module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.ChainConditions.Goldie

@[expose] public section

universe u

namespace DartLean

/-! # `T_101235` — semiprime ∧ right Goldie ∧ right co-Hopfian ⟹ semisimple

**Proof.**  By Goldie's theorem (Lam, *Lectures on Modules and Rings*, (11.13)/(11.14)), in a
semiprime right Goldie ring every essential right ideal contains a regular element.  A regular
element has zero right annihilator, so right co-Hopfianity makes it a unit.  So every regular
element is a unit, `R` is its own classical right quotient ring, and that ring is semisimple
(`Goldie.isSemisimpleRing_of_forall_isUnit`, applied to `Rᵐᵒᵖ`).

Only "every regular element is a unit" is used from co-Hopfianity.  The left-handed form
(`T_101235_left`: semiprime ∧ left Goldie ∧ left co-Hopfian) is the same argument without the
passage to `Rᵐᵒᵖ`.

**Citation.**  None: this project's own proof; the ingredient is Goldie's theorem.
-/

variable {R : Type u} [Ring R]

/-- **Left form**: a semiprime left Goldie ring that is left co-Hopfian (`l(x) = 0` ⟹ `x` unit)
is semisimple. -/
theorem T_101235_left : P_11 R ∧ P_86.left R ∧ P_83.left R → P_5 R := by
  rintro ⟨hsemi, hGl, hcH⟩
  have hns := Goldie.isLeftNonsingular_of_semiprime hsemi hGl.2
  exact Goldie.isSemisimpleRing_of_forall_isUnit hsemi hns hGl.1 fun a ha =>
    hcH a (mem_nonZeroDivisors_iff.mp ha).2

/-- **T_101235** (`0:11 ∧ 3:86 ∧ 3:83 ⟹ 0:5`): *semiprime ∧ right Goldie ∧ right co-Hopfian ⟹
semisimple.* -/
@[dart_ring_theorem]
theorem T_101235 : P_11 R ∧ P_86.right R ∧ P_83.right R → P_5 R := by
  rintro ⟨hsemi, hGl, hcH⟩
  have h : P_5 Rᵐᵒᵖ := T_101235_left ⟨P_11.symmetric hsemi, hGl, hcH⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_5).mpr h

end DartLean
