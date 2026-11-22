module

public import DartLean.Slop.Rings.R_198.Def
public import Mathlib.Algebra.Polynomial.Degree.Units
public import DartLean.Ring
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_198_units_eq :
    units R_198 = {p | ∃ c : Quaternion ℝ, c ≠ 0 ∧ p = Polynomial.C c} := by
  ext p
  change IsUnit (p : Polynomial (Quaternion ℝ)) ↔ _
  rw [Polynomial.isUnit_iff]
  simp only [isUnit_iff_ne_zero, ne_eq]
  exact ⟨fun ⟨r, h, e⟩ => ⟨r, h, e.symm⟩, fun ⟨c, h, e⟩ => ⟨c, h, e.symm⟩⟩

end DartLean
