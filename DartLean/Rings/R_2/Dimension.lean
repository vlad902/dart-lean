module

public import DartLean.Rings.R_2.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Data.Rat.Encodable
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_2_card_eq : Cardinal.mk R_2 = ℵ₀ := by
  simp [R_2]

@[dart_ring_fact]
theorem R_2_krullDim_eq : ringClassicalKrullDim R_2 = 0 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (ringKrullDim_eq_zero_of_field _)

end DartLean
