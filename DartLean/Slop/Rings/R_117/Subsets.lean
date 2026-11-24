module

public import DartLean.Slop.Rings.R_117.Def
public import DartLean.Slop.MonoidAlgebra.OrderedGroupAlgebraJacobson
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

namespace DartLean

/-! # Subsets of `R_117`

The units of `ℚ[ℚ]` are the nonzero monomials `c · x^q`. -/

@[dart_ring_fact]
theorem R_117_units_eq :
    units R_117 = {x | ∃ (q c : ℚ), c ≠ 0 ∧ x = AddMonoidAlgebra.single q c} := by
  ext x
  simp only [units, Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨q, c, hc, h⟩ := OrderedGroupAlgebra.exists_single_of_isUnit (R := ℚ) (A := ℚ) hx
    exact ⟨q, c, hc, h⟩
  · rintro ⟨q, c, hc, rfl⟩
    refine isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-q) c⁻¹, ?_⟩
    change AddMonoidAlgebra.single q c * AddMonoidAlgebra.single (-q) c⁻¹ = (1 : AddMonoidAlgebra ℚ ℚ)
    rw [AddMonoidAlgebra.single_mul_single, mul_inv_cancel₀ hc, add_neg_cancel]
    rfl

end DartLean
