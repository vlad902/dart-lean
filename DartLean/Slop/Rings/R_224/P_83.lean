module

public import DartLean.Slop.Rings.R_224.P_94
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

/-! # A regular nonunit in the Herbera–Menal restricted product -/

namespace DartLean

open R_224 Filter

/-- The constant sequence of second differential operators is regular. An inverse
would evaluate to an inverse in the coefficient ring at all but finitely many places. -/
@[dart_ring_property]
theorem not_P_83_left_R_224 : ¬ P_83.left R_224 := by
  intro h
  have hz : R_125.z ≠ 0 := DiffPoly.X_ne_zero (d := R_125.derivative)
  have hreg : const R_125.z ∈ nonZeroDivisors R_224 :=
    (mem_nonZeroDivisors_iff_eval_ne_zero _).mpr fun _ he =>
      hz (R_125.toFrac_injective (he.trans (map_zero R_125.toFrac).symm))
  obtain ⟨u, hu⟩ := h (const R_125.z) (mem_nonZeroDivisors_iff.mp hreg).2
  obtain ⟨i, hi⟩ := (↑(u⁻¹) : R_224).property.exists
  obtain ⟨a, ha⟩ := hi
  have he := congrArg (eval i) u.mul_inv
  rw [map_mul, map_one, hu] at he
  change R_125.toFrac R_125.z * eval i (↑(u⁻¹) : R_224) = 1 at he
  change R_125.toFrac a = eval i (↑(u⁻¹) : R_224) at ha
  rw [← ha, ← map_mul, ← map_one R_125.toFrac] at he
  exact R_125.not_isUnit_z (IsUnit.of_mul_eq_one a (R_125.toFrac_injective he))

end DartLean
