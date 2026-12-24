module

public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.RingTheorems.T_100191
public import DartLean.Slop.RingTheorems.T_101482
public import DartLean.Slop.RingTheorems.T_471

@[expose] public section

universe u

namespace DartLean

/-! # `T_102359` — left CS `I_0` rings: IC ⟺ right UGP

**Statement.** *"ring is CS on the left AND ring is `I_0` AND ring is an IC ring ⟺ ring is CS on
the left AND ring is `I_0` AND ring is a UGP ring on the right"*.

The converse is `T_471` on the opposite ring.  No published source is known; the proof is
assembled from
`singular_le_jacobson_of_P_48` (`T_100191`, `Z(_R R) ⊆ J(R)` in every `I_0` ring) and the
principal-CS multiplier argument
`CSUniqueGenerator.right_ugp_of_principal_cs_of_singular_le_jacobson` (`T_101482`). -/

variable {R : Type u} [Ring R]

/-- **T_102359** (side codes `2:110 ∧ 0:48 ∧ 0:158 ⟺ 2:110 ∧ 0:48 ∧ 3:157`). -/
@[dart_ring_theorem]
theorem T_102359 : P_110.left R ∧ P_48 R ∧ P_158 R ↔
    P_110.left R ∧ P_48 R ∧ P_157.right R := by
  refine and_congr_right_iff.mpr fun hcs => and_congr_right_iff.mpr fun h48 => ⟨?_, ?_⟩
  · intro hic
    refine CSUniqueGenerator.right_ugp_of_principal_cs_of_singular_le_jacobson ?_ ?_ hic
    · intro a
      obtain ⟨D, ⟨D', hD⟩, ha⟩ := isCSRing_of_P_110 hcs (Ideal.span {a})
      obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
      exact ⟨e, he, ha⟩
    · intro z hz
      exact singular_le_jacobson_of_P_48 h48
        (mem_singularIdeal.mp (TwoSidedIdeal.mem_asIdeal.mp hz))
  · intro hugp
    exact (P_158.symmetric_iff R).mpr (T_471 (R := Rᵐᵒᵖ) hugp)

/-- Right-handed mirror of **T_102359**: *right CS `I_0` rings: IC ⟺ left UGP*. -/
theorem T_102359_right : P_110.right R ∧ P_48 R ∧ P_158 R ↔
    P_110.right R ∧ P_48 R ∧ P_157.left R := by
  rw [P_158.symmetric_iff' R, P_48.symmetric_iff' R,
    RingProperty.left_iff_right_op R (P := P_157)]
  exact T_102359 (R := Rᵐᵒᵖ)

end DartLean
