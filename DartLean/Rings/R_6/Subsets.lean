module

public import DartLean.Rings.R_6.Def
public import DartLean.Rings.R_1.Subsets
public import Mathlib.RingTheory.Jacobson.Polynomial

@[expose] public section

open Cardinal Polynomial

namespace DartLean

@[dart_ring_fact]
theorem R_6_units_eq : units R_6 = {1, -1} := by
  dsimp [R_6, units]
  ext u
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp h
    have := Int.isUnit_iff.mp hr
    simp [← hru]
    norm_cast
  · rcases h with rfl | rfl <;> simp

end DartLean
