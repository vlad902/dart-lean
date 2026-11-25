module

public import DartLean.Slop.RingTheorems.T_100238
public import DartLean.Slop.RingTheorems.T_100245
public import DartLean.Slop.RingTheorems.T_101311
public import DartLean.Slop.RingTheorems.T_118

@[expose] public section

namespace DartLean

/-! # Continuous rings with opposite-side ACC on annihilators

ACC on left annihilators supplies orthogonal finiteness. Right continuity
then supplies finite right uniform dimension, and left CS allows transfer
of ACC to right annihilators. A right continuous ring with that chain
condition is semiprimary.
-/

/-- Right continuity, left CS and ACC on left annihilators imply semiprimaryness.
Left uniformity suffices for left CS, and semiprimaryness gives nilpotent
Jacobson radical. No exact published statement was identified. -/
@[dart_ring_theorem]
theorem T_101312 {R : Type*} [Ring R] :
    P_89.left R ∧ P_92.right R ∧ P_110.left R → P_20 R := by
  rintro ⟨hacc, hcont, hcs⟩
  have horth : P_39 R := T_118 (Or.inl hacc)
  have hdim : P_85.right R := (T_100245_continuous ⟨horth, hcont⟩).2
  have haccRight := T_101311_mirror ⟨hdim, hacc, hcs⟩
  exact (P_20.symmetric_iff' R).mpr (T_100238 (R := Rᵐᵒᵖ) ⟨hcont, haccRight⟩)

/-- The left-handed form, obtained by passage to the opposite ring. -/
theorem T_101312_mirror {R : Type*} [Ring R] :
    P_89.right R ∧ P_92.left R ∧ P_110.right R → P_20 R := by
  simpa only [← RingProperty.right_iff_left_op R, ← RingProperty.left_iff_right_op R,
    ← P_20.symmetric_iff' R] using (T_101312 (R := Rᵐᵒᵖ))

end DartLean
