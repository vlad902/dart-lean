module

public import DartLean.Slop.Rings.R_7.Def
public import DartLean.Rings.R_2.Def
public import DartLean.Ring
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Jacobson.Polynomial

@[expose] public section

open Cardinal Polynomial

namespace DartLean

-- `R_7 := Polynomial ℚ` is NOT a field (`X` is nonzero but not a unit), so DART's "ℚ∖{0}" here
-- means the *constant* polynomials with nonzero coefficient, i.e. the image of `C`.
@[dart_ring_fact]
theorem R_7_units_eq : units R_7 = Polynomial.C '' {q : ℚ | q ≠ 0} := by
  dsimp [units, R_7]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Polynomial.isUnit_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, isUnit_iff_ne_zero.mp hr, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, isUnit_iff_ne_zero.mpr hq, rfl⟩

end DartLean
