module

public import DartLean.Slop.Rings.R_175.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

open scoped LaurentPolynomial

namespace DartLean

-- `ℚ[T;T⁻¹]` is the localization of the Jacobson ring `ℚ[X]` (Jacobson since `ℚ` is Artinian)
-- away from `X`; localizations of Jacobson rings are Jacobson (`isJacobsonRing_localization`).
-- Combined with being a domain (so `⊥` is radical), its Jacobson radical is `⊥`.
@[dart_ring_fact]
theorem R_175_jacobson_eq : Ring.jacobson R_175 = ⊥ := by
  dsimp [R_175]
  have hj : IsJacobsonRing (LaurentPolynomial ℚ) :=
    isJacobsonRing_localization (S := LaurentPolynomial ℚ) (Polynomial.X : Polynomial ℚ)
  have := Ideal.radical_eq_jacobson (R := LaurentPolynomial ℚ) ⊥
  rwa [Ideal.jacobson_bot, Ideal.radical_bot_of_isReduced, eq_comm] at this

@[dart_ring_fact]
theorem R_175_zeroDivisors_eq : zeroDivisors R_175 = {0} := by
  dsimp [R_175, zeroDivisors]
  ext x
  exact (not_congr (mem_nonZeroDivisors_iff_ne_zero (M₀ := LaurentPolynomial ℚ))).trans not_not

@[dart_ring_fact]
theorem R_175_idempotents_eq : idempotents R_175 = {0, 1} := by
  dsimp [R_175, idempotents]
  ext x
  exact IsIdempotentElem.iff_eq_zero_or_one (G₀ := LaurentPolynomial ℚ)

@[dart_ring_fact]
theorem R_175_nilpotents_eq : nilpotents R_175 = {0} := by
  dsimp [R_175, nilpotents]
  ext x
  exact isNilpotent_iff_eq_zero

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
