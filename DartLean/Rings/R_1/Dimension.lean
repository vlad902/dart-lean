module

public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.PID

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_1_card_eq : Cardinal.mk R_1 = ℵ₀ := by
  simp [R_1]

@[dart_ring_fact]
theorem R_1_krullDim_eq : ringClassicalKrullDim R_1 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  dsimp [R_1]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one _ Int.not_isField

end DartLean
