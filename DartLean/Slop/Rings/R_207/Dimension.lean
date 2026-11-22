module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_207.Def
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.RingTheory.Nagata

@[expose] public section

namespace DartLean

/-- DART's `DIM_000001` (Krull dimension) for `RING_000207`: `2`, by
`MvPolynomial.ringKrullDim_of_isNoetherianRing` (`dim ℚ[x, y] = dim ℚ + 2`). -/
@[dart_ring_fact]
theorem R_207_krullDim_eq : ringClassicalKrullDim R_207 = 2 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  dsimp [R_207]
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

end DartLean
