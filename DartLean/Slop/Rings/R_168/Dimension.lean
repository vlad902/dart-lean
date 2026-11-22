module

public import DartLean.Slop.Rings.R_168.Def
public import DartLean.Slop.Dimension.KrullDimFamilies
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Rings.R_168.Properties
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.EReal.Inv

@[expose] public section

namespace DartLean

/-- **`#R_168 = ℵ₀`** (DART `DIM_000003`): the `Countable` and `Infinite` instances of `Def.lean`. -/
@[dart_ring_fact]
theorem R_168_card_eq : Cardinal.mk R_168 = Cardinal.aleph0 := by
  exact Cardinal.mk_eq_aleph0 R_168

/-- **`ringKrullDim R_168 = 1`** (`DIM_000001`): `R_168 = R(ℤ, ℤ)` is the eventually-constant
ring over `ℤ`, and `dim R(D, S) = max (dim D) (dim S)` (`EvConst.ringKrullDim_eq`): every prime
contains the kernel of a coordinate projection or of the tail map, both onto `ℤ`. -/
@[dart_ring_fact]
theorem R_168_krullDim_eq : ringClassicalKrullDim R_168 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  change ringKrullDim (EvConst (⊤ : Subring ℤ)) = 1
  rw [EvConst.ringKrullDim_eq, ringKrullDim_eq_of_ringEquiv (Subring.topEquiv (R := ℤ)),
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField, max_self]

/-- DART `DIM_000004` (left) for `RING_000168`: **`2`**.  A countable semihereditary ring has
`gl.dim ≤ 2`, and `R_168` is not hereditary. -/
@[dart_ring_fact]
theorem R_168_globalDimension_eq : globalDimension.{0} R_168 = 2 :=
  globalDimension_eq_two_of_countable_of_P_71_left P_71_left_R_168 not_P_70_left_R_168

end DartLean
