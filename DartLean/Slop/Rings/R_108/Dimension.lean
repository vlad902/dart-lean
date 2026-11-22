module

public import DartLean.Slop.Rings.R_108.Def
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

universe u

namespace DartLean

/-- **`#R_108 prm = #prm.k`** (DART `DIM_000003`): the differential polynomial ring `k[x; d]` is
`ℕ →₀ k` as a set, and `k` is infinite (characteristic `0`). -/
@[dart_ring_fact]
theorem R_108_card_eq (prm : R_108.Param.{u}) : Cardinal.mk (R_108 prm) = Cardinal.mk prm.k := by
  change Cardinal.mk (ℕ →₀ prm.k) = _
  have : Infinite prm.k := inferInstance
  rw [Cardinal.mk_finsupp_lift_of_infinite']
  simp only [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
  exact max_eq_right (Cardinal.aleph0_le_mk prm.k)

end DartLean
