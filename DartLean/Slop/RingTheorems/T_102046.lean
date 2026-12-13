module

public import DartLean.Slop.RingTheorems.T_102046.Structure
public import DartLean.Slop.RingTheorems.T_102046.Uniform

@[expose] public section

/-! # Ikeda–Nakayama rings with both annihilator ACCs are Ore

The decomposition uses the quasi-continuity of IN rings (Camillo, Nicholson, and
Yousif, *Ikeda–Nakayama Rings*, Theorem 5). It reduces the Ore condition to one
semiprimary factor, where regular elements are units, and uniform IN factors.
On a uniform factor, the IN identity finds a left multiplier in the Ore colon
whose powers avoid the maximal annihilator of a nonzero left ideal. Comparing
two principal ideals then excludes a kernel on the other side. The argument
for the Ore implication is original.
-/

namespace DartLean

variable {R : Type*} [Ring R]

/-- The left-handed form follows by reducing to the uniform factors. -/
theorem T_102046_left : P_89.left R ∧ P_89.right R ∧ P_106.left R → P_94.left R := by
  rintro ⟨hl, hr, hIN⟩
  exact IkedaNakayamaOre.p94_left_of_uniformFactors hl hr hIN
    (fun hleft hright hin huniform => IkedaNakayamaOre.p94_left_of_uniform hleft hright hin huniform)

/-- A right IN ring with ACC on both left and right annihilators is right Ore. -/
@[dart_ring_theorem]
theorem T_102046 : P_89.left R ∧ P_89.right R ∧ P_106.right R → P_94.right R := by
  rintro ⟨hl, hr, hIN⟩
  exact T_102046_left (R := Rᵐᵒᵖ) ⟨hr, (RingProperty.left_iff_right_op R).mp hl, hIN⟩

end DartLean
