module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Rings.R_50.Def
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

open MvPolynomial

namespace DartLean

/-- An element of `R_50` with nonzero residue is a unit: it is a unit scalar plus a nilpotent. -/
theorem isUnit_of_ev_50_ne_zero {z : R_50} (hz : ev_50 z ≠ 0) : IsUnit z := by
  have hcu : IsUnit (π_50 (C (ev_50 z))) := by
    refine IsUnit.of_mul_eq_one (π_50 (C (ev_50 z)⁻¹)) ?_
    rw [← map_mul, ← MvPolynomial.C_mul, mul_inv_cancel₀ hz, map_one, map_one]
  have hn : IsNilpotent (z - π_50 (C (ev_50 z))) := by
    refine R_50_isNilpotent_of_ev_eq_zero ?_
    rw [map_sub, ev_50_π]
    simp
  have := hn.isUnit_add_left_of_commute hcu (Commute.all _ _)
  simpa using this

@[dart_ring_property]
theorem P_23_R_50 : P_23 R_50 := by
  dsimp [P_23]
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  by_cases h : ev_50 a = 0
  · refine Or.inr (isUnit_of_ev_50_ne_zero ?_)
    rw [map_sub, map_one, h, sub_zero]
    exact one_ne_zero
  · exact Or.inl (isUnit_of_ev_50_ne_zero h)

end DartLean
