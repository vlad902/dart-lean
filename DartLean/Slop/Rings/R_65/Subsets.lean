module

public import DartLean.Slop.Rings.R_65.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

open Polynomial

namespace DartLean

@[dart_ring_fact]
theorem R_65_zeroDivisors_eq : zeroDivisors R_65 = {0} := by
  dsimp [zeroDivisors]; ext x; simp

@[dart_ring_fact]
theorem R_65_idempotents_eq : idempotents R_65 = {0, 1} := by
  dsimp [idempotents]; ext x; simp

@[dart_ring_fact]
theorem R_65_nilpotents_eq : nilpotents R_65 = {0} := by
  dsimp [nilpotents]; ext x; simp

@[dart_ring_fact]
theorem R_65_units_eq : units R_65 = (IsLocalRing.maximalIdeal R_65 : Set R_65)ᶜ :=
  units_eq_compl_maximalIdeal R_65

/-- **The maximal ideal of `RING_000065`** is the extension of `m_89` (the cusp). -/
@[dart_ring_fact]
theorem R_65_maximalIdeal_eq :
    IsLocalRing.maximalIdeal R_65 = Ideal.map ι_65 m_89 :=
  (Localization.AtPrime.map_eq_maximalIdeal (I := m_89)).symm

/-- **The Jacobson radical of `RING_000065`** is its maximal ideal. -/
@[dart_ring_fact]
theorem R_65_jacobson_eq : Ring.jacobson R_65 = Ideal.map ι_65 m_89 :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal R_65).trans R_65_maximalIdeal_eq

end DartLean
