module

public import DartLean.Slop.Rings.R_175.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

open scoped LaurentPolynomial

namespace DartLean

/-- The units of `ℚ[x, x⁻¹]` are the monomials `c·xⁿ`, `c ≠ 0`. -/
theorem R_175_mem_units_iff (p : R_175) :
    p ∈ units R_175 ↔ ∃ n : ℤ, ∃ c : ℚ, c ≠ 0 ∧ p = LaurentPolynomial.C c * LaurentPolynomial.T n := by
  refine (AddMonoidAlgebra.isUnit_iff_of_twoUniqueSums (D := ℚ) (G := ℤ)
    (p := (p : AddMonoidAlgebra ℚ ℤ))).trans ?_
  simp only [isUnit_iff_ne_zero, isAddUnit_iff_exists_neg]
  constructor
  · rintro ⟨g, c, -, hc, h⟩
    exact ⟨g, c, hc, h.trans (LaurentPolynomial.single_eq_C_mul_T c g)⟩
  · rintro ⟨g, c, hc, h⟩
    exact ⟨g, c, ⟨-g, add_neg_cancel g⟩, hc, h.trans (LaurentPolynomial.single_eq_C_mul_T c g).symm⟩

/-- `units R_175` as a set (`R_175_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_175_units_eq :
    (units R_175 : Set R_175) =
      {p : R_175 | ∃ n : ℤ, ∃ c : ℚ, c ≠ 0 ∧ p = LaurentPolynomial.C c * LaurentPolynomial.T n} :=
  Set.ext fun y => R_175_mem_units_iff (p := y)

end DartLean
