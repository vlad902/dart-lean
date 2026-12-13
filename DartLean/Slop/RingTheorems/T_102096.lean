module

public import DartLean.Slop.Distributive.DistributiveDCC
public import DartLean.Slop.Distributive.DistributiveAnnMininjective
public import DartLean.Slop.Injectivity.RightMininjectiveHelpers

@[expose] public section

/-! # Either-side annihilator ACC and distributivity imply opposite mininjectivity

The same-side ACC case reduces to `DistribAnn.exists_eq_mul`. In the opposite ACC case, annihilator duality gives
DCC on the distributive side. In each factor, either there are no minimal right ideals or
regularity off the completely prime radical shows that the ring is local. The ring is then
a left chain ring with nilpotent radical. The nilpotence step uses the opposite-ring form
of the descent in Ferrero–Törner (*Rings with annihilator chain conditions and right
distributive rings*, 1993, Lemma 7(ii)). The cited result concerns the local
argument. The exact implication uses the factor decomposition proved here.
-/

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_102096 : (P_89.left R ∨ P_89.right R) ∧ P_104.left R → P_179.right R := by
  rintro ⟨hl | hr, hd⟩
  · exact RightMin.P_179_right_of_elem fun k y hk0 hmin hy =>
      DistribAnn.exists_eq_mul hd hl hk0 hmin hy
  rcases subsingleton_or_nontrivial R with h | h
  · apply P_179_left_iff_elementwise.mpr
    intro a ha
    exact (ha.1 (Subsingleton.elim _ _)).elim
  exact DistributiveDCCFactors.right_of_factors MP_5_P_179 hd (T_120.mp hr)
    (fun hdist hDCC _ hP hPJ hnil => DistributiveDCCLocal.right_mininjective hdist hDCC hP hPJ hnil)

theorem T_102096_mirror :
    (P_89.left R ∨ P_89.right R) ∧ P_104.right R → P_179.left R := by
  rintro ⟨hl | hr, hd⟩
  · exact (RingProperty.left_iff_right_op R).mpr
      (T_102096 ⟨Or.inr ((RingProperty.left_iff_right_op R).mp hl), hd⟩)
  · exact (RingProperty.left_iff_right_op R).mpr (T_102096 ⟨Or.inl hr, hd⟩)

end DartLean
