module

public import DartLean.Slop.Rings.R_207.Def
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import DartLean.Ring
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Socle.SocleReduced

@[expose] public section

open MvPolynomial

namespace DartLean

@[dart_ring_fact]
theorem R_207_units_eq : units R_207 = {f | ∃ c : ℚ, c ≠ 0 ∧ f = MvPolynomial.C c} := by
  ext f
  change IsUnit (f : MvPolynomial (Fin 2) ℚ) ↔ _
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  simp only [isUnit_iff_ne_zero, ne_eq]
  exact Iff.rfl

end DartLean
