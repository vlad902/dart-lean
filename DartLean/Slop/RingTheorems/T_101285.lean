module

public import DartLean.Slop.Annihilators.SquareFreeMcCoy
public import DartLean.Slop.Distributive.McCoyRules

@[expose] public section

/-! # Quasi-continuity and opposite-sided McCoy imply same-sided McCoy

Two disjoint isomorphic left ideals in a left quasi-continuous ring extend essentially to
disjoint isomorphic summands. The corresponding orthogonal idempotents give matrix units,
which obstruct either McCoy property. Thus the left regular module is square free, which
implies the left McCoy property.
-/

namespace DartLean

open MulOpposite QCTypes

universe u

variable {R : Type u} [Ring R]

/-- A left quasi-continuous ring that is McCoy on either side is square free on the left. -/
theorem sqFree_of_P_109_left_of_P_156 (hqc : P_109.left R)
    (hmc : P_156.left R ∨ P_156.right R) : SqFree (⊤ : Submodule R R) := by
  intro U V _ _ hUV hUVeq
  by_contra hU0
  obtain ⟨φ⟩ := hUVeq
  have hqc' := QuasiContIC.isQC_of_P_109 hqc
  obtain ⟨A, hA, hUA⟩ := hqc'.c1 U
  obtain ⟨B, hB, hVB⟩ := hqc'.c1 V
  have hAB := disjoint_of_isEssentialIn hUA hVB hUV
  obtain ⟨ψ⟩ := QuasiContIC.nonempty_equiv_of_essential hqc' hA hB hAB hUA hVB φ
  obtain ⟨C, hC⟩ := hqc'.c3 A B hA hB hAB
  have hAe : IsCompl A (B ⊔ C) :=
    ⟨hAB.disjoint_sup_right_of_disjoint_sup_left hC.disjoint,
      codisjoint_iff.mpr (by rw [← sup_assoc, hC.sup_eq_top])⟩
  have hBk : IsCompl B (A ⊔ C) :=
    ⟨hAB.symm.disjoint_sup_right_of_disjoint_sup_left (sup_comm A B ▸ hC.disjoint),
      codisjoint_iff.mpr (by rw [← sup_assoc, sup_comm B A, hC.sup_eq_top])⟩
  let p := A.projection (B ⊔ C) hAe
  let q := B.projection (A ⊔ C) hBk
  let e := p 1
  let k := q 1
  have hpe (x : R) : p x = x * e := by
    simpa [e, smul_eq_mul] using p.map_smul x (1 : R)
  have hqk (x : R) : q x = x * k := by
    simpa [k, smul_eq_mul] using q.map_smul x (1 : R)
  have hemem : e ∈ A := Submodule.projection_apply_mem hAe 1
  have hkmem : k ∈ B := Submodule.projection_apply_mem hBk 1
  have he : IsIdempotentElem e := (hpe e).symm.trans
    (Submodule.projection_apply_left hAe ⟨e, hemem⟩)
  have hk : IsIdempotentElem k := (hqk k).symm.trans
    (Submodule.projection_apply_left hBk ⟨k, hkmem⟩)
  have hAspan : A = Ideal.span ({e} : Set R) := by
    apply le_antisymm
    · intro x hx
      exact Ideal.mem_span_singleton'.mpr ⟨x, (hpe x).symm.trans (Submodule.projection_apply_left hAe ⟨x, hx⟩)⟩
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hemem)
  have hBspan : B = Ideal.span ({k} : Set R) := by
    apply le_antisymm
    · intro x hx
      exact Ideal.mem_span_singleton'.mpr ⟨x, (hqk x).symm.trans (Submodule.projection_apply_left hBk ⟨x, hx⟩)⟩
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hkmem)
  have he0 : e ≠ 0 := by
    intro h
    exact hU0 (le_bot_iff.mp (by simpa [hAspan, h] using hUA.le))
  have hek : e * k = 0 := (hqk e).symm.trans
    (Submodule.projection_apply_right hBk ⟨e, Submodule.mem_sup_left hemem⟩)
  have hke : k * e = 0 := (hpe k).symm.trans
    (Submodule.projection_apply_right hAe ⟨k, Submodule.mem_sup_left hkmem⟩)
  let ψ' := (LinearEquiv.ofEq _ _ hAspan.symm).trans
    (ψ.trans (LinearEquiv.ofEq _ _ hBspan))
  obtain ⟨a, b, hab, hba⟩ := InternalCancellation.exists_mul_eq_of_linearEquiv he hk ψ'
  have ha : e * a = a * k := by rw [← hab, ← hba, mul_assoc]
  have hb : k * b = b * e := by rw [← hba, ← hab, mul_assoc]
  rcases hmc with hl | hr
  · refine ExchangeMcCoy.not_P_156_left_of_matrixUnit he (u := e * a) (v := b) ?_ ?_ ?_ he0 hl
    · rw [← mul_assoc, he.eq]
    · rw [ha, mul_assoc, hke, mul_zero]
    · rw [mul_assoc, hab, he.eq]
  · refine ExchangeMcCoy.not_P_156_left_of_matrixUnit (R := Rᵐᵒᵖ)
      (E := op e) (u := op (k * b)) (v := op a) ?_ ?_ ?_ ?_ ?_ hr
    · exact congrArg op he.eq
    · change op ((k * b) * e) = op (k * b)
      rw [hb, mul_assoc, he.eq]
    · change op (e * (k * b)) = 0
      rw [← mul_assoc, hek, zero_mul, op_zero]
    · change op (a * (k * b)) = op e
      rw [← mul_assoc, ← ha, mul_assoc, hab, he.eq]
    · exact fun h => he0 (op_injective h)

/-- Left quasi-continuous and right McCoy rings are left McCoy. -/
@[dart_ring_theorem]
theorem T_101285 : P_109.left R ∧ P_156.right R → P_156.left R :=
  fun ⟨hqc, hmc⟩ => SquareFreeMcCoy.P_156_left_of_sqFree (sqFree_of_P_109_left_of_P_156 hqc (.inr hmc))

/-- Right quasi-continuous and left McCoy rings are right McCoy. -/
theorem T_101285_right : P_109.right R ∧ P_156.left R → P_156.right R :=
  fun ⟨hqc, hmc⟩ => T_101285 (R := Rᵐᵒᵖ) ⟨hqc, (RingProperty.left_iff_right_op R).mp hmc⟩

end DartLean
