module

public import Mathlib.Algebra.Ring.ULift

@[expose] public section

universe u v

namespace DartLean

/-! # A generic universe-polymorphic infinite-product witness

`MP_6` quantifies over *literal* dependent products `∀ i, R i` with `ι, R i : Type u`.  A family
ring `R : ι → Type v` with `ι, R i` fixed in `Type v` (e.g. `v = 0`, as most concrete family rings
in this repo are) therefore does not directly instantiate `MP_6.{u}` for an arbitrary ambient
universe `u` — it must first be lifted, pointwise, to `Type (max v u)`, exactly the way
`DartLean/Slop/Products/PiBooleanProducts.lean` does for the constant family `𝔽₂`.  This file provides the
same construction *generically*, for an arbitrary index type and family, so it can be reused by
any property whose `MP_6` witness is an infinite product of a non-constant family
(`RING_000208`'s `∏ᵢ Rᵢ`, `Rᵢ = ℚ[x, y⃗]/(xy⃗)`, being the motivating example). -/

variable {ι : Type v} (R : ι → Type v) [∀ i, Ring (R i)]

/-- The index type, lifted to `Type (max v u)`. -/
abbrev ULiftIdx (ι : Type v) : Type (max v u) := ULift.{u} ι

/-- The family, lifted pointwise to `Type (max v u)`. -/
abbrev ULiftFamily (i : ULiftIdx.{u} ι) : Type (max v u) := ULift.{u} (R i.down)

instance instRingULiftFamily (i : ULiftIdx.{u} ι) : Ring (ULiftFamily.{u} R i) := ULift.ring

/-- **The generic `MP_6` witness equivalence.**  `∀ i : ULift ι, ULift (R i.down) ≃+*
ULift (∀ i, R i)` — the literal dependent product `MP_6` demands, over the lifted index type,
agrees with the `ULift` of the un-lifted product. -/
def piUliftFamilyEquiv : (∀ i : ULiftIdx.{u} ι, ULiftFamily.{u} R i) ≃+* ULift.{u} (∀ i, R i) where
  toFun f := ULift.up fun i => (f (ULift.up i)).down
  invFun g i := ULift.up (g.down i.down)
  left_inv _f := rfl
  right_inv _g := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end DartLean
