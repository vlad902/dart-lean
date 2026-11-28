module

public import DartLean.Slop.CSContinuous.SemiregularCSQuotient
public import DartLean.Slop.Regular.ContinuousRegularUnitRegular
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

/-! # Semiregular left CS directly finite rings have stable range one

The Jacobson quotient inherits left CS and direct finiteness. As it is regular,
the left-hand forms of Goodearl's Theorems 13.17 and 9.17, together with
Corollary 4.2, give unit-regularity there. Stable range one lifts over the radical.
These regular-ring ingredients are in Goodearl's *Von Neumann Regular Rings*; no
published source for the semiregular implication is known.
-/

namespace DartLean

variable {R : Type*} [Ring R]

/-- A semiregular left CS directly finite ring has stable range one. -/
@[dart_ring_theorem]
theorem T_101474 : P_110.left R ∧ P_50 R ∧ P_41 R → P_27 R := by
  rintro ⟨hCS, h50, hdf⟩
  have hCSq := isCSRing_quotient_jacobson_of_isSemiregularRing
    (isCSRing_of_P_110 hCS) (isSemiregularRing_of_p50 h50)
  have hdfq := UtumiUnitRegular.isDedekindFiniteMonoid_quotient_jacobson hdf
  exact isStableRange1_of_quotient_jacobson (isStableRange1_of_isUnitRegular
    (isUnitRegular_of_isVonNeumannRegular_of_isCSRing h50.2 hCSq hdfq))

end DartLean
