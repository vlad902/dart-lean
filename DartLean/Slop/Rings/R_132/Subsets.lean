module

public import DartLean.Slop.Rings.R_132.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

namespace DartLean

/-- **The maximal ideal of `RING_000132`** is the extension of `m_132 = (x, y, z)`. -/
@[dart_ring_fact]
theorem R_132_maximalIdeal_eq (prm : R_132.Param.{u}) :
    IsLocalRing.maximalIdeal (R_132 prm) =
      Ideal.map (algebraMap (A_132 prm) (Localization.AtPrime (m_132 prm))) (m_132 prm) :=
  (Localization.AtPrime.map_eq_maximalIdeal (I := m_132 prm)).symm

/-- **Units** of `RING_000132`: the complement of the extension of `m_132`. -/
@[dart_ring_fact]
theorem R_132_units_eq (prm : R_132.Param.{u}) :
    units (R_132 prm) =
      ((Ideal.map (algebraMap (A_132 prm) (Localization.AtPrime (m_132 prm))) (m_132 prm) :
        Ideal (R_132 prm)) : Set (R_132 prm))ᶜ := by
  rw [units_eq_compl_maximalIdeal, R_132_maximalIdeal_eq]

/-- **The Jacobson radical of `RING_000132`** is its maximal ideal. -/
@[dart_ring_fact]
theorem R_132_jacobson_eq (prm : R_132.Param.{u}) :
    Ring.jacobson (R_132 prm) =
      Ideal.map (algebraMap (A_132 prm) (Localization.AtPrime (m_132 prm))) (m_132 prm) :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal (R_132 prm)).trans (R_132_maximalIdeal_eq prm)

end DartLean
