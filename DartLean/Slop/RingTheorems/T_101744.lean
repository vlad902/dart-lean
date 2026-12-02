module

public import DartLean.Slop.RingTheorems.T_101285
public import DartLean.Slop.RingTheorems.T_101743

@[expose] public section

/-! # Semiprimitive quasi-continuous McCoy rings are Abelian

In a quasi-continuous regular module, having the same-sided McCoy property excludes
disjoint isomorphic nonzero submodules via the matrix-unit obstruction. Hence complementary
idempotent columns are orthogonal. Their mixed corners lie in the Jacobson radical, so
semiprimitivity forces each idempotent to be central. No published source for this implication
was found.
-/

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- A semiprimitive left quasi-continuous McCoy ring is Abelian. -/
@[dart_ring_theorem]
theorem T_101744 : P_6 R ∧ P_109.left R ∧ P_156.left R → P_40 R := by
  rintro ⟨hJ, hqc, hmc⟩ e he x
  have hsq := sqFree_of_P_109_left_of_P_156 hqc (.inl hmc)
  have hc := QuasiContIC.central_of_orth (QuasiContIC.isQC_of_P_109 hqc) hJ he
    (QCTypes.orth_span_of_squareFree_top hsq he)
  exact ((Semigroup.mem_center_iff.mp hc) x).symm

/-- Right-handed form of the Abelian criterion. -/
theorem T_101744_right : P_6 R ∧ P_109.right R ∧ P_156.right R → P_40 R := by
  rintro ⟨hJ, hqc, hmc⟩
  exact (SymmetricRingProperty.symmetric_iff R P_40).mpr (T_101744 (R := Rᵐᵒᵖ)
    ⟨P_6.symmetric hJ, hqc, hmc⟩)

end DartLean
