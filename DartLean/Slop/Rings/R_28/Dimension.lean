module

public import DartLean.Slop.Rings.R_28.Def
public import DartLean.Slop.OreExtension.DiffPolyUniformDimension
public import DartLean.Slop.RingTheorems.T_571
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.ChainConditions.UdimRingEquiv

@[expose] public section

universe u

namespace DartLean

/-- **`#R_28 prm = #prm.k`** (DART `DIM_000003`): the differential polynomial ring `k[x; d]` is
`ℕ →₀ k` as a set, and `k` is infinite (characteristic `0`). -/
@[dart_ring_fact]
theorem R_28_card_eq (prm : R_28.Param.{u}) : Cardinal.mk (R_28 prm) = Cardinal.mk prm.k := by
  change Cardinal.mk (ℕ →₀ prm.k) = _
  have : Infinite prm.k := inferInstance
  rw [Cardinal.mk_finsupp_lift_of_infinite']
  simp only [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
  exact max_eq_right (Cardinal.aleph0_le_mk prm.k)

/-- The left uniform dimension of the differential polynomial ring is that of its
coefficient ring. The value can be infinite. -/
@[dart_ring_fact]
theorem R_28_udim_eq (prm : R_28.Param.{u}) :
    udim (R_28 prm) (R_28 prm) = udim prm.k prm.k :=
  DiffPoly.udim_eq_coeff prm.d (T_571_left prm.simple)

/-- The right uniform dimension is the left calculation for the opposite coefficient ring. -/
@[dart_ring_fact]
theorem R_28_udim_op_eq (prm : R_28.Param.{u}) :
    udim (R_28 prm)ᵐᵒᵖ (R_28 prm)ᵐᵒᵖ = udim prm.kᵐᵒᵖ prm.kᵐᵒᵖ := by
  change udim (DiffPoly prm.d)ᵐᵒᵖ (DiffPoly prm.d)ᵐᵒᵖ = _
  rw [← udim_ringEquiv (DiffPoly.oppositeEquiv prm.d)]
  exact DiffPoly.udim_eq_coeff prm.d.op (T_571_left (inferInstance : IsSimpleRing prm.kᵐᵒᵖ))

end DartLean
