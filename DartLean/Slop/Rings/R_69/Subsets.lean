module

public import DartLean.Slop.Rings.R_69.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

namespace DartLean

open KrullPoly

/-- **The maximal ideal of `ℤ_(2)`** is the extension of `(2)`. -/
theorem R_69_maximalIdeal_map_eq :
    IsLocalRing.maximalIdeal R_69 = Ideal.map (algebraMap ℤ R_69) m_69 :=
  (IsLocalization.AtPrime.map_eq_maximalIdeal m_69 R_69).symm

/-- **The Jacobson radical of `ℤ_(2)`** is its maximal ideal. -/
@[dart_ring_fact]
theorem R_69_jacobson_eq : Ring.jacobson R_69 = Ideal.map (algebraMap ℤ R_69) m_69 :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal R_69).trans R_69_maximalIdeal_map_eq

@[dart_ring_fact]
theorem R_69_maximalIdeal_eq : IsLocalRing.maximalIdeal R_69 = Ideal.span {(2 : R_69)} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (p := m_69) (Rₚ := R_69), m_69,
    Ideal.map_span]
  congr 1
  rw [Set.image_singleton]
  congr 1
  exact map_ofNat _ 2

/-- **Units** of `ℤ_(2)`: the elements not divisible by `2`. -/
@[dart_ring_fact]
theorem R_69_units_eq : units R_69 = {x | ¬ (2 : R_69) ∣ x} := by
  rw [units_eq_compl_maximalIdeal, R_69_maximalIdeal_eq]
  ext x
  simp [Ideal.mem_span_singleton]

theorem R_69_isUnit_of_not_two_dvd {a : R_69} (h : ¬ (2 : R_69) ∣ a) : IsUnit a := by
  by_contra hu
  refine h (Ideal.mem_span_singleton.mp ?_)
  rw [← R_69_maximalIdeal_eq]
  exact (IsLocalRing.mem_maximalIdeal a).mpr hu

end DartLean
