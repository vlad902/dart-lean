module

public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Rings.R_94.Monomials

@[expose] public section

open MvPolynomial

namespace DartLean

/-- In `R_94`, `x₂ x₃ ≠ 0` (0-based indices `1, 2`): no generator divides `x₂ x₃`. -/
theorem R_94_x1_mul_x2_ne_zero : π_94 (X 1) * π_94 (X 2) ≠ 0 := by
  rw [← map_mul]
  have hmon : (X 1 * X 2 : S_94) = monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
    rw [monomial_single_add, ← X_pow_eq_monomial, pow_one, pow_one]
  rw [hmon]
  refine monomial_ne_zero_of_94 ?_
  rintro ⟨e, he, hle⟩
  rcases he with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · have := hle i
    simp only [Finsupp.single_eq_same, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at this
    split_ifs at this <;> omega
  · have hi := hle i
    have hj := hle j
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hi hj
    split_ifs at hi hj <;> omega

/-- `RING_000094` is not Armendariz (`PROP_000155`): `(x₂ + x₃ t)(x₂ - x₃ t) = x₂² - x₃² t² = 0`
but `x₂ x₃ ≠ 0` (`3 < 2 · 2`). -/
@[dart_ring_property]
theorem not_P_155_R_94 : ¬ P_155 R_94 := by
  intro h
  have hsq : ∀ i : ℕ, π_94 (X i) * π_94 (X i) = 0 := fun i => by
    rw [← map_mul, π_94_eq_zero_iff, ← pow_two]; exact X_sq_mem_I_94 i
  set a : R_94 := π_94 (X 1)
  set b : R_94 := π_94 (X 2)
  have ha : a * a = 0 := hsq 1
  have hb : b * b = 0 := hsq 2
  have hfg : (Polynomial.C a + Polynomial.C b * Polynomial.X) *
      (Polynomial.C a - Polynomial.C b * Polynomial.X) = 0 := by
    have : (Polynomial.C a + Polynomial.C b * Polynomial.X) *
        (Polynomial.C a - Polynomial.C b * Polynomial.X) =
        Polynomial.C (a * a) - Polynomial.C (b * b) * Polynomial.X ^ 2 := by
      simp only [map_mul]; ring
    rw [this, ha, hb]; simp
  have h01 : a * (-b) = 0 := by simpa using h _ _ hfg 0 1
  rw [mul_neg, neg_eq_zero] at h01
  exact R_94_x1_mul_x2_ne_zero h01

end DartLean
