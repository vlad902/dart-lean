module

public import DartLean.Slop.Rings.R_88.Def
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import DartLean.Ring
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.RingTheory.Jacobson.Radical

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_88_units_eq : units R_88 = {f | ∃ c : ℝ, c ≠ 0 ∧ f = MvPolynomial.C c} := by
  ext f
  change IsUnit (f : MvPolynomial ℕ ℝ) ↔ _
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  simp only [isUnit_iff_ne_zero, ne_eq]
  exact Iff.rfl

end DartLean
