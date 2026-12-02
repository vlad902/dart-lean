module

public import DartLean.Slop.Injectivity.SimpleInjectiveGoldieQF
public import DartLean.Slop.RingTheorems.T_101482

@[expose] public section

/-! # Internal cancellation and unique generation under CS and annihilator ACC

By Mewborn–Winton, the left singular ideal is nilpotent under ACC on left annihilators.
The forward implication now follows by restricting a multiplier to the essential closure
of a principal left ideal and using internal cancellation. The converse is Khurana–Lam,
*Rings with internal cancellation*, Theorem 6.2. No published source for the
forward implication is known.
-/

namespace DartLean

variable {R : Type*} [Ring R]

/-- On left CS rings with ACC on left annihilators, internal cancellation is equivalent to
right unique generation. -/
@[dart_ring_theorem]
theorem T_101726 : P_110.left R ∧ P_89.left R ∧ P_158 R ↔
    P_110.left R ∧ P_89.left R ∧ P_157.right R := by
  refine and_congr_right_iff.mpr fun hcs => and_congr_right_iff.mpr fun hacc => ⟨?_, ?_⟩
  · intro hic
    apply CSUniqueGenerator.right_ugp_of_principal_cs_of_singular_le_jacobson _ _ hic
    · intro a
      obtain ⟨D, ⟨D', hD⟩, ha⟩ := isCSRing_of_P_110 hcs (Ideal.span {a})
      obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
      exact ⟨e, he, ha⟩
    · intro z hz
      exact SimpleInjectiveQF.mem_jacobson_of_isEssential hacc
        (mem_singularIdeal.mp (TwoSidedIdeal.mem_asIdeal.mp hz))
  · exact fun hugp => (P_158.symmetric_iff R).mpr (T_471 (R := Rᵐᵒᵖ) hugp)

/-- On right CS rings with ACC on right annihilators, internal cancellation is equivalent to
left unique generation. -/
theorem T_101726_mirror : P_110.right R ∧ P_89.right R ∧ P_158 R ↔
    P_110.right R ∧ P_89.right R ∧ P_157.left R := by
  rw [P_158.symmetric_iff' R, RingProperty.left_iff_right_op R (P := P_157)]
  exact T_101726 (R := Rᵐᵒᵖ)

end DartLean
