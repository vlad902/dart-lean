module

public import DartLean.Slop.CSContinuous.CSIsotypicComponentAction
public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Slop.RingTheorems.T_101482

@[expose] public section

/-! # Internal cancellation and unique generation in left Kasch left CS rings

An element with essential left annihilator kills every isotypic component of the left
socle on the right. For left CS left Kasch rings, the matching between those components
and the left primitive ideals puts this element in the Jacobson radical.
The forward implication then uses the principal-ideal argument for left CS rings. The converse
is Khurana–Lam, *Rings with internal cancellation*, Theorem 6.2. No published source for
the forward implication is known.
-/

namespace DartLean

variable {R : Type*} [Ring R]

open KaschCSPI FPFKaschFT

private theorem singular_le_jacobson_of_cs_of_kasch (hcs : P_110.left R) (hk : P_81.left R) :
    (singularIdeal R).asIdeal ≤ Ring.jacobson R := by
  obtain ⟨σ, hmatch, hcover⟩ := exists_primitive_match hk hcs
  intro z hz
  have he := mem_singularIdeal.mp (TwoSidedIdeal.mem_asIdeal.mp hz)
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine Submodule.mem_sInf.mpr fun M hM => ?_
  let P : primSet R := ⟨_, annihilator_mem_primSet hk hM⟩
  obtain ⟨c, hc⟩ := hcover P
  apply annihilator_quot_le M
  change z ∈ P.val
  rw [← hc]
  apply hmatch c
  intro x hx
  apply mem_leftAnnihilator_singleton.mp
  apply socle_le_of_isEssential he
  exact TauCeti.le_socle_iff_isSemisimpleModule.mpr (inferInstance : IsSemisimpleModule R c) hx

/-- On left CS left Kasch rings, right UGP is equivalent to internal cancellation. -/
@[dart_ring_theorem]
theorem T_101703 : P_110.left R ∧ P_81.left R ∧ P_158 R ↔
    P_110.left R ∧ P_81.left R ∧ P_157.right R := by
  refine and_congr_right_iff.mpr fun hcs => and_congr_right_iff.mpr fun hk => ⟨?_, ?_⟩
  · intro hic
    refine CSUniqueGenerator.right_ugp_of_principal_cs_of_singular_le_jacobson ?_
      (singular_le_jacobson_of_cs_of_kasch hcs hk) hic
    intro a
    obtain ⟨D, ⟨D', hD⟩, ha⟩ := isCSRing_of_P_110 hcs (Ideal.span {a})
    obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
    exact ⟨e, he, ha⟩
  · exact fun hugp => (P_158.symmetric_iff R).mpr (T_471 (R := Rᵐᵒᵖ) hugp)

/-- On right CS right Kasch rings, left UGP is equivalent to internal cancellation. -/
theorem T_101703_mirror : P_110.right R ∧ P_81.right R ∧ P_158 R ↔
    P_110.right R ∧ P_81.right R ∧ P_157.left R := by
  rw [P_158.symmetric_iff' R, RingProperty.left_iff_right_op R (P := P_157)]
  exact T_101703 (R := Rᵐᵒᵖ)

end DartLean
