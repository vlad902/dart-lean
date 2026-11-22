module

public import DartLean.Slop.Rings.R_167.Def
public import DartLean.Slop.Rings.R_167.Properties
public import DartLean.Ring

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_167_units_eq : units R_167 = {1, -1} := by
  ext f
  change IsUnit (f : MvPolynomial ℕ ℤ) ↔ _
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  simp [Int.isUnit_iff]

end DartLean
