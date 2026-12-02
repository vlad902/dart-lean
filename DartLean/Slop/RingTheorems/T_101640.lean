module

public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.RingTheorems.T_101639

@[expose] public section

/-! # Stably finite left Bézout left nonsingular rings are left Ore

The same cyclic relation argument as in the Abelian case applies. Direct finiteness
of the two-by-two matrix ring makes the matrix of relations invertible, so its
first entry has zero left annihilator. No published source for this implication
was found.
-/

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101640 : P_67.left R ∧ P_42 R ∧ P_73.left R → P_94.left R := by
  rintro ⟨hb, hf, hns⟩
  let : IsBezout R := hb
  let : IsStablyFiniteRing R := hf
  exact BezoutNonsingularOre.leftOre hns (.inr inferInstance)

/-- The right-handed form of the implication. -/
theorem T_101640_mirror : P_67.right R ∧ P_42 R ∧ P_73.right R → P_94.right R :=
  fun ⟨hb, hf, hns⟩ => T_101640 (R := Rᵐᵒᵖ) ⟨hb, P_42.symmetric hf, hns⟩

end DartLean
