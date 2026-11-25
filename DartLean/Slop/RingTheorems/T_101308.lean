module

public import DartLean.Slop.RingTheorems.T_101307

@[expose] public section

/-! # Left self-injective right perfect rings are semiprimary

The completion argument for the right Loewy layers works with either handedness of perfectness.
To exhaust the layers under right perfectness, left self-injectivity is used to put the left
socle inside the right socle. If the right layers stabilize at the annihilator of `J^n`,
a left socle element above this layer annihilates `J^(n+1)` on the right, a contradiction.
-/

namespace DartLean

/-- Left self-injective right perfect rings are semiprimary. -/
@[dart_ring_theorem]
theorem T_101308 {R : Type*} [Ring R] : P_80.left R ∧ P_82.right R → P_20 R :=
  fun ⟨hsi, hp⟩ => PerfectSelfInjective.semiprimary_of_perfect hsi (Or.inr hp)

/-- Right self-injective left perfect rings are semiprimary. -/
theorem T_101308_right {R : Type*} [Ring R] : P_80.right R ∧ P_82.left R → P_20 R :=
  fun ⟨hsi, hp⟩ => (SymmetricRingProperty.symmetric_iff R P_20).mpr
    (T_101308 (R := Rᵐᵒᵖ) ⟨hsi, (RingProperty.left_iff_right_op R).mp hp⟩)

end DartLean
