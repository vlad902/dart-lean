module

public import DartLean.Slop.Rings.R_33.Def
public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Rings.R_33.P_generated
public import DartLean.Slop.RingTheorems.T_141
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

section

/-- `R_33` is infinite: `ℤ → R_33` is injective (`R_33_algebraMap_injective`). -/
theorem R_33_infinite : Infinite R_33 :=
  Infinite.of_injective (algebraMap ℤ R_33) R_33_algebraMap_injective

end

open Cardinal

/-- `ringKrullDim R_33 = 1`: `≤ 1` from `Ring.DimensionLEOne` (via `Ring.krullDimLE_iff`), and
`≥ 1` (i.e. not `≤ 0`) because a domain of dimension `≤ 0` is a field
(`Ring.KrullDimLE.isField_of_isDomain`), while `R_33` is not (`R_33_not_isField`). -/
@[dart_ring_fact]
theorem R_33_krullDim_eq : ringClassicalKrullDim R_33 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine eq_of_le_of_not_lt ?_ fun h' ↦ R_33_not_isField ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  · have h'' : ringKrullDim R_33 ≤ 0 := Order.le_of_lt_succ h'
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    exact Ring.KrullDimLE.isField_of_isDomain

/-! ## `DIM_000005` (weak global dimension) for `RING_000033`

`R_33`, the ring of all algebraic integers, is a **Bézout domain** (`R_33_isBezout`) that is not a
field (`R_33_not_isField`: `1/2` is not an algebraic integer), so its weak global dimension is
exactly `1` — `≤ 1` because every submodule of a free module over a Bézout domain is torsion
free, hence flat (`weakGlobalDim_le_one_of_isBezout`, Stacks 0539), and `≠ 0` because a
commutative domain of weak dimension `0` is von Neumann regular, hence a field.

`R_33` is *not* hereditary (a hereditary domain is Dedekind, hence Noetherian, and `R_33` is
not), so the `weakGlobalDim ≤ globalDimension` route used for most `DIM_000005` cells is unavailable
here; the Bézout route is the only one.  DART's `DIM_000004` (global dimension) for this ring is
a separate question and is not settled here.

Both DART cells are `1`: `R_33` is commutative, so `R_33ᵐᵒᵖ` is again a Bézout domain that is not
a field (`P_68_right_R_33`).
-/

end DartLean
