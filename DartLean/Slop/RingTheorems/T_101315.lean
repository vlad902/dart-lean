module

public import DartLean.Slop.Injectivity.FIAccQF
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_78
public import DartLean.Slop.RingTheorems.T_91
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.Slop.RingTheorems.T_101384

@[expose] public section

universe u

namespace DartLean

/-! # `T_101315` — ACC on left annihilators ∧ right FI-injective ⟺ QF

A QF ring is left Noetherian (so it has ACC on left annihilators) and right self-injective (so right
FI-injective).

**Citation.**  No published source is known for right FI-injective ∧ ACC on left annihilators ⟹ QF
(Faith's theorem, Faith–Huynh 2002 Thm 4.1, needs right self-injectivity).

Proof of `⟹`.  Right FI-injective rings are right P-injective (`T_160`), so with ACC on left
annihilators the Jacobson radical is nilpotent (`T_101384`).  Then `FIAccQF.P_19_of_P_21`: the ring
is right perfect, its left socle is essential and finitely generated (`FISocleFG.P_99_left`), so it has finite
left uniform dimension, and `FIGoldieQF.P_19_of_P_21` gives QF. -/

variable {R : Type u} [Ring R]

/-- **T_101315**: ACC on left annihilators ∧ right FI-injective ⟺ quasi-Frobenius. -/
@[dart_ring_theorem]
theorem T_101315 : P_89.left R ∧ P_108.right R ↔ P_19 R := by
  constructor
  · rintro ⟨h89, h108⟩
    exact FIAccQF.P_19_of_P_21 h108 h89 (T_101384 ⟨h89, T_160 (R := Rᵐᵒᵖ) h108⟩)
  · intro h19
    obtain ⟨h64, h80⟩ := T_78_mirror.mp h19
    exact ⟨(T_116_mirror.mp (T_10 h64)).1, T_91 (R := Rᵐᵒᵖ) h80⟩

/-- Mirror of `T_101315`. -/
theorem T_101315_mirror : P_89.right R ∧ P_108.left R ↔ P_19 R := by
  rw [RingProperty.right_iff_left_op R (P := P_89), RingProperty.left_iff_right_op R (P := P_108)]
  exact (T_101315 (R := Rᵐᵒᵖ)).trans (SymmetricRingProperty.symmetric_iff' R P_19).symm

end DartLean
