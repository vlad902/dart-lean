module

public import DartLean.Slop.Distributive.DistributiveDCC
public import DartLean.Slop.Distributive.DistributiveUniqueGeneration
public import DartLean.Slop.RingProperties.P_157.Meta

@[expose] public section

/-! # Either-side annihilator ACC and distributivity imply opposite unique generation

Use the established same-side ACC proof when the chain condition is on the distributive
side. Otherwise DCC on left annihilators gives the finite factor reduction. On each
completely prime factor, the defects of the two generator multipliers are in the
Jacobson radical by the regularity argument of Ferrero–Törner
(*Rings with annihilator chain conditions and right distributive rings*, 1993,
the discussion following Corollary 9). The exact implication uses the factor
decomposition proved here.
-/

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_102104 : (P_89.left R ∨ P_89.right R) ∧ P_104.left R → P_157.right R := by
  rintro ⟨hl | hr, hd⟩
  · exact DistributiveUniqueGeneration.right_ugp hd hl
  rcases subsingleton_or_nontrivial R with h | h
  · intro a b _
    exact ⟨1, isUnit_one, Subsingleton.elim _ _⟩
  exact DistributiveDCCFactors.right_of_factors MP_5_P_157 hd (T_120.mp hr)
    (fun hdist hDCC _ hP hPJ _ => DistributiveDCCLocal.right_ugp hdist hDCC hP hPJ)

theorem T_102104_mirror :
    (P_89.left R ∨ P_89.right R) ∧ P_104.right R → P_157.left R := by
  rintro ⟨hl | hr, hd⟩
  · exact (RingProperty.left_iff_right_op R).mpr
      (T_102104 ⟨Or.inr ((RingProperty.left_iff_right_op R).mp hl), hd⟩)
  · exact (RingProperty.left_iff_right_op R).mpr (T_102104 ⟨Or.inl hr, hd⟩)

end DartLean
