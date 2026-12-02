module

public import DartLean.Slop.RingTheorems.T_101462.LowerCorner
public import DartLean.Slop.RingTheorems.T_101462.PeirceOre
import DartLean.Slop.Localization.OpNonZeroDivisors
public import DartLean.Slop.RingProperties.P_94.Def

@[expose] public section

namespace DartLean

open T101462 QuasiContIC BezoutQCOre

variable {R : Type*} [Ring R]

private theorem exists_left_ore (hB : P_67.left R) (hQC : P_109.right R)
    (r s : R) (hs : s ∈ nonZeroDivisors R) :
    ∃ c k : R, c ∈ nonZeroDivisors R ∧ c * r = k * s := by
  let h : IsBezout R := hB
  let _ : IsBezout Rᵐᵒᵖᵐᵒᵖ := IsBezout.of_bijective (RingEquiv.opOp R).toRingHom
    (RingEquiv.opOp R).bijective
  have hQC' := isQC_of_P_109 hQC
  obtain ⟨e, he, hd, hi, hz⟩ := exists_triangular_part hQC'
  let _ : IsBezout he.Cornerᵐᵒᵖ := lowerCorner_isBezout he hz
  let _ : IsDedekindFiniteMonoid he.Cornerᵐᵒᵖ := lowerCorner_isDedekindFinite he hd.sqFree
  obtain ⟨c, k, hc, hk⟩ := exists_ore_peirce he hd hi hz (lowerCorner_P109 he hz hQC')
    (MulOpposite.op r) (MulOpposite.op s) (op_mem_nonZeroDivisors hs)
  exact ⟨c.unop, k.unop, unop_mem_nonZeroDivisors hc, congrArg MulOpposite.unop hk⟩

/-- A left Bézout, right quasi-continuous ring is left Ore.

The right regular module splits into orthogonal square-free and injective
summands, using the square-free decomposition of Mohamed–Müller,
*Continuous and Discrete Modules*, Proposition 2.35 and Theorem 2.37.
Bézoutness kills one off-diagonal corner. The directly finite corner supplies
a regular Ore denominator from a unimodular pair of rows; injectivity extends
the equation across the remaining off-diagonal corner. -/
@[dart_ring_theorem]
theorem T_101462 : P_67.left R ∧ P_109.right R → P_94.left R := by
  classical
  rintro ⟨hB, hQC⟩
  have ore (r : R) (s : nonZeroDivisors R) := exists_left_ore hB hQC r s s.property
  refine ⟨{
    ore_right_cancel := fun r₁ r₂ s h => ⟨1, by
      rw [Submonoid.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 (r₁ - r₂)
        (by rw [sub_mul, h, sub_self]))⟩
    oreNum := fun r s => (ore r s).choose_spec.choose
    oreDenom := fun r s => ⟨(ore r s).choose, (ore r s).choose_spec.choose_spec.1⟩
    ore_eq := fun r s => (ore r s).choose_spec.choose_spec.2 }⟩

/-- A right Bézout, left quasi-continuous ring is right Ore. -/
theorem T_101462_right : P_67.right R ∧ P_109.left R → P_94.right R :=
  fun ⟨hB, hQC⟩ => T_101462 (R := Rᵐᵒᵖ)
    ⟨hB, P_109.well_defined (RingEquiv.opOp R) hQC⟩

end DartLean
