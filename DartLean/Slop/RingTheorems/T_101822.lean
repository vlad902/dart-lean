module

public import DartLean.Slop.Radicals.HereditaryRadical

@[expose] public section

/-! # Hereditary NI rings are 2-primal

The ideal of nilpotents of a left hereditary NI ring is contained in the prime radical.
Shin's Proposition 1.11 (*Prime ideals and sheaf representation of a pseudo symmetric ring*)
then gives 2-primality. No published source for the hereditary implication is known.
-/

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101822 : P_33 R ∧ P_70.left R → P_34 R := by
  rintro ⟨hNI, hhered⟩
  apply NITwoPrimal.P_34_of_P_33 hNI
  intro P hP x hx
  exact primeRadical_le hP <|
    HereditaryRadical.mem_primeRadical_of_forall_isNilpotent_mul hhered (fun r => hNI.2.2 x r hx)

/-- The right hereditary form. -/
theorem T_101822_mirror : P_33 R ∧ P_70.right R → P_34 R :=
  fun ⟨hNI, hhered⟩ => (P_34.symmetric_iff R).mpr
    (T_101822 (R := Rᵐᵒᵖ) ⟨(P_33.symmetric_iff R).mp hNI, hhered⟩)

end DartLean
