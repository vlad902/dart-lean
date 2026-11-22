module

public import DartLean.Rings.R_6.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.Polynomial.Cardinal
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.KrullDimension.Polynomial

@[expose] public section

open Cardinal Polynomial

namespace DartLean

@[dart_ring_fact]
theorem R_6_card_eq : Cardinal.mk R_6 = ℵ₀ := by
  unfold R_6
  rw [Polynomial.cardinalMk_eq_max]
  simp

@[dart_ring_fact]
theorem R_6_krullDim_eq : ringClassicalKrullDim R_6 = 2 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  dsimp [R_6]
  simp [IsPrincipalIdealRing.ringKrullDim_eq_one _ Int.not_isField]
  rfl

end DartLean
