module

public import DartLean.Slop.Rings.R_125.LocalizationDetection
public import DartLean.Slop.Rings.R_125.P_27
public import DartLean.Slop.Rings.R_66.Subsets
public import Mathlib.Algebra.Polynomial.Degree.Units

@[expose] public section

/-! # Units of the second Weyl algebra -/

namespace DartLean

open R_125 in
private theorem eq_diffPoly_C_of_isUnit {f : DiffPoly derivative} (hf : IsUnit f) :
    f = DiffPoly.C derivative (DiffPoly.coeff derivative f 0) := by
  apply DiffPoly.ext_coeff
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have hn : DiffPoly.coeff derivative f (n + 1) = 0 :=
      degLe_zero_of_isUnit hf _ (Nat.zero_lt_succ n)
    simp [hn]

/-- The units of the second Weyl algebra over `ℚ` are the nonzero rational scalars. -/
@[dart_ring_fact]
theorem R_125_units_eq :
    (units R_125 : Set R_125) = {u : R_125 | ∃ c : ℚ, c ≠ 0 ∧ u = algebraMap ℚ R_125 c} := by
  ext u
  change IsUnit u ↔ ∃ c : ℚ, c ≠ 0 ∧ u = algebraMap ℚ R_125 c
  constructor
  · rintro ⟨w, rfl⟩
    let C := DiffPoly.C R_125.derivative
    let p := DiffPoly.coeff R_125.derivative (w : R_125) 0
    let q := DiffPoly.coeff R_125.derivative (↑w⁻¹ : R_125) 0
    have hp : (w : R_125) = C p := eq_diffPoly_C_of_isUnit w.isUnit
    have hq : (↑w⁻¹ : R_125) = C q := eq_diffPoly_C_of_isUnit w⁻¹.isUnit
    have hpq : p * q = 1 := by
      apply DiffPoly.C_injective R_125.derivative
      rw [map_mul, map_one, ← hp, ← hq]
      exact Units.mul_inv w
    have hqp : q * p = 1 := by
      apply DiffPoly.C_injective R_125.derivative
      rw [map_mul, map_one, ← hp, ← hq]
      exact Units.inv_mul w
    have := R_66_isDomain
    obtain ⟨a, ha, he⟩ := Polynomial.isUnit_iff.mp
      (show IsUnit p from ⟨⟨p, q, hpq, hqp⟩, rfl⟩)
    obtain ⟨c, hc, rfl⟩ := (R_66_mem_units_iff a).mp ha
    exact ⟨c, hc, hp.trans (congrArg C he.symm)⟩
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map (algebraMap ℚ R_125)

end DartLean
