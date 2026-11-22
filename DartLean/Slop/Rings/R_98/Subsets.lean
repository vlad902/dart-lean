module

public import DartLean.Slop.Rings.R_98.Def
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import DartLean.Ring

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_98_units_eq (prm : R_98.Param) :
    units (R_98 prm) = {f | ∃ c : ℚ, c ≠ 0 ∧ f = MvPolynomial.C c} := by
  ext f
  change IsUnit (f : MvPolynomial (Fin prm.n) ℚ) ↔ _
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  simp only [isUnit_iff_ne_zero, ne_eq]
  exact Iff.rfl

end DartLean
