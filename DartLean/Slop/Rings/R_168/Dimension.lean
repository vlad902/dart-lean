module

public import DartLean.Slop.Rings.R_168.Def
public import DartLean.Slop.Dimension.KrullDimFamilies
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.EReal.Inv
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.KrullDimension.PID

@[expose] public section

namespace DartLean

/-- **`ringKrullDim R_168 = 1`** (`DIM_000001`): `R_168 = R(ℤ, ℤ)` is the eventually-constant
ring over `ℤ`, and `dim R(D, S) = max (dim D) (dim S)` (`EvConst.ringKrullDim_eq`): every prime
contains the kernel of a coordinate projection or of the tail map, both onto `ℤ`. -/
@[dart_ring_fact]
theorem R_168_krullDim_eq : ringClassicalKrullDim R_168 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  change ringKrullDim (EvConst (⊤ : Subring ℤ)) = 1
  rw [EvConst.ringKrullDim_eq, ringKrullDim_eq_of_ringEquiv (Subring.topEquiv (R := ℤ)),
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField, max_self]

end DartLean
