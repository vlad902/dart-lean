module

public import Mathlib.Algebra.MonoidAlgebra.Defs

@[expose] public section

namespace DartLean

/-! # Coordinates in a group algebra over a finite group

For a **finite** group `G` every element of `R[G]` is a plain coefficient vector `G → R`, and
the product is the ordinary convolution `(x·y)_g = ∑_h x_h y_{h⁻¹g}`.  `coeff_mul_univ` puts
Mathlib's `MonoidAlgebra.coeff_mul_apply_left` (a `Finsupp.sum` over the support) into that
`Finset.univ` form, and `eq_zero_iff_coeff` turns `x = 0` into a coordinate statement.  Together
these reduce a universally quantified identity in `R[G]` to a **decidable** statement about
functions `G → R` whenever `R` is a finite decidable ring. -/

open MonoidAlgebra

variable {R G : Type*} [Semiring R] [Group G] [Fintype G]

theorem coeff_mul_univ (x y : MonoidAlgebra R G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff h * y.coeff (h⁻¹ * g) := by
  rw [MonoidAlgebra.coeff_mul_apply_left]
  exact Finsupp.sum_fintype _ _ (by simp)

omit [Fintype G] in
theorem eq_zero_iff_coeff (x : MonoidAlgebra R G) : x = 0 ↔ ∀ g, x.coeff g = 0 := by
  constructor
  · rintro rfl g; simp
  · intro h
    apply MonoidAlgebra.coeff_injective
    exact Finsupp.ext h

end DartLean
