module

public import DartLean.Slop.Rings.R_89.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

namespace DartLean

open Polynomial

/-! # Subsets of `R_89`

The units of `ℚ[t², t³] ⊆ ℚ[t]` are the nonzero constants. -/

@[dart_ring_fact]
theorem R_89_units_eq :
    units R_89 = {x | ∃ q : ℚ, q ≠ 0 ∧ x = algebraMap ℚ R_89 q} := by
  ext x
  simp only [units, Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hu : IsUnit (x : ℚ[X]) := hx.map R_89.val
    obtain ⟨r, hr, hrx⟩ := Polynomial.isUnit_iff.mp hu
    refine ⟨r, isUnit_iff_ne_zero.mp hr, Subtype.ext ?_⟩
    simp [← hrx, Polynomial.algebraMap_eq]
  · rintro ⟨q, hq, rfl⟩
    exact (isUnit_iff_ne_zero.mpr hq).map (algebraMap ℚ R_89)

end DartLean
