module

public import DartLean.Slop.Rings.R_175.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Encodable
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open scoped LaurentPolynomial

namespace DartLean

@[dart_ring_fact]
theorem R_175_krullDim_eq : ringClassicalKrullDim R_175 = 1 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (IsPrincipalIdealRing.ringKrullDim_eq_one R_175 R_175_not_isField)

/-- **`#R_175 = ℵ₀`** (DART `DIM_000003`): Laurent polynomials over `ℚ` are countable, and infinite since the ring is not a field. -/
@[dart_ring_fact]
theorem R_175_card_eq : Cardinal.mk R_175 = Cardinal.aleph0 := by
  have h : Cardinal.mk R_175 = Cardinal.mk (AddMonoidAlgebra ℚ ℤ) := rfl
  rw [h, AddMonoidAlgebra.cardinalMk_of_infinite]
  simp

end DartLean
