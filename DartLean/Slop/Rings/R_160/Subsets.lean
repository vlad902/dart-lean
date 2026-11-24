module

public import DartLean.Slop.Rings.R_160.Properties
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

namespace DartLean

/-! # Subsets of `R_160`

`R_160` is a discrete valuation ring with uniformizer `2`, so its maximal ideal is `(2)`. -/

@[dart_ring_fact]
theorem R_160_maximalIdeal_eq :
    IsLocalRing.maximalIdeal R_160 = Ideal.span {(2 : R_160)} :=
  (AlgebraicPadicInt.irreducible_p (p := 2)).maximalIdeal_eq

@[dart_ring_fact]
theorem R_160_jacobson_eq : Ring.jacobson R_160 = Ideal.span {(2 : R_160)} :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal R_160).trans R_160_maximalIdeal_eq

@[dart_ring_fact]
theorem R_160_units_eq : units R_160 = (↑(Ideal.span {(2 : R_160)}) : Set R_160)ᶜ := by
  rw [units_eq_compl_maximalIdeal, R_160_maximalIdeal_eq]

end DartLean
