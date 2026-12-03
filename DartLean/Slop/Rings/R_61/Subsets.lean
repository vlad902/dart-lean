module

public import DartLean.Slop.Rings.R_61.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

open Cardinal MvPolynomial

namespace DartLean

/-- **The maximal ideal of `RING_000061 = ℚ[X,Y]_{(X,Y)}`** is the extension of `(X, Y) = ker (eval 0)`
(`m_61`). -/
@[dart_ring_fact]
theorem R_61_maximalIdeal_eq :
    IsLocalRing.maximalIdeal R_61 = Ideal.map (algebraMap Q2_61 R_61) m_61 :=
  (IsLocalization.AtPrime.map_eq_maximalIdeal m_61 R_61).symm

/-- **Units** of `RING_000061`: the complement of the extension of `(X, Y)`. -/
@[dart_ring_fact]
theorem R_61_units_eq :
    units R_61 = (Ideal.map (algebraMap Q2_61 R_61) m_61 : Set R_61)ᶜ := by
  rw [units_eq_compl_maximalIdeal, R_61_maximalIdeal_eq]

/-- **The Jacobson radical of `RING_000061`** is its maximal ideal, the extension of `(X, Y)`. -/
@[dart_ring_fact]
theorem R_61_jacobson_eq : Ring.jacobson R_61 = Ideal.map (algebraMap Q2_61 R_61) m_61 :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal R_61).trans R_61_maximalIdeal_eq

end DartLean
