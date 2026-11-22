module

public import DartLean.Slop.Rings.R_69.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

namespace DartLean

open KrullPoly

@[dart_ring_fact]
theorem R_69_zeroDivisors_eq : zeroDivisors R_69 = {0} := by
  dsimp [zeroDivisors]
  ext r
  simp [mem_nonZeroDivisors_iff_ne_zero]

@[dart_ring_fact]
theorem R_69_nilpotents_eq : nilpotents R_69 = {0} := by
  dsimp [nilpotents]
  ext r
  simp [isNilpotent_iff_eq_zero]

@[dart_ring_fact]
theorem R_69_idempotents_eq : idempotents R_69 = {0, 1} := by
  dsimp [idempotents]
  ext r
  simp [IsIdempotentElem.iff_eq_zero_or_one]

@[dart_ring_fact]
theorem R_69_units_eq : units R_69 = (IsLocalRing.maximalIdeal R_69 : Set R_69)ᶜ :=
  units_eq_compl_maximalIdeal R_69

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

theorem R_69_isUnit_of_not_two_dvd {a : R_69} (h : ¬ (2 : R_69) ∣ a) : IsUnit a := by
  by_contra hu
  refine h (Ideal.mem_span_singleton.mp ?_)
  rw [← R_69_maximalIdeal_eq]
  exact (IsLocalRing.mem_maximalIdeal a).mpr hu

end DartLean
