module

public import DartLean.Slop.Localization.GoldieQuotient
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.Algebra.Star.Basic

@[expose] public section

/-! # Extending an involution of an Ore domain to its division ring -/

namespace DartLean.GoldieQuotient

open MulOpposite OreLocalization

variable {R : Type*} [Ring R] [IsDomain R] [OreSet (nonZeroDivisors R)] [StarRing R]

local notation "D" => OreLocalization (nonZeroDivisors R) R

/-- The extension of the star anti-homomorphism, viewed as a ring homomorphism
into the opposite of the fraction division ring. -/
noncomputable def starToOpposite : D →+* Dᵐᵒᵖ :=
  lift ((ι : R →+* D).op.comp starRingEquiv.toRingHom) fun s hs => by
    refine isUnit_iff_ne_zero.mpr fun h => ?_
    have hzero : ((ι : R →+* D).op.comp starRingEquiv.toRingHom) 0 = 0 := map_zero _
    have hi : Function.Injective (ι : R →+* D) := ι_injective
    have hop : Function.Injective (ι : R →+* D).op := fun _ _ he =>
      unop_injective (hi (congrArg unop he))
    exact (nonZeroDivisors.ne_zero hs) ((hop.comp starRingEquiv.injective) (h.trans hzero.symm))

@[simp]
theorem starToOpposite_ι (a : R) : starToOpposite (ι a : D) = op (ι (star a)) :=
  lift_ι _ _ _

theorem starToOpposite_twice (x : D) :
    (starToOpposite (starToOpposite x).unop).unop = x := by
  let f : D →+* D := (RingEquiv.opOp D).symm.toRingHom.comp
    (starToOpposite.op.comp starToOpposite)
  have heq : f = RingHom.id D := by
    apply ringHom_ext
    ext a
    change (starToOpposite (starToOpposite (ι a : D)).unop).unop = ι a
    rw [starToOpposite_ι, unop_op, starToOpposite_ι, unop_op, star_star]
  exact RingHom.congr_fun heq x

/-- An involution on an Ore domain induces one on its division ring of fractions. -/
@[instance_reducible]
noncomputable def fractionStarRing : StarRing D where
  star x := (starToOpposite x).unop
  star_involutive := starToOpposite_twice
  star_mul x y := by change (starToOpposite (x * y)).unop = _; rw [map_mul, unop_mul]
  star_add x y := by change (starToOpposite (x + y)).unop = _; rw [map_add, unop_add]

theorem fractionStarRing_ι (a : R) :
    fractionStarRing.star (ι a : D) = ι (star a) :=
  congrArg unop (starToOpposite_ι a)

end DartLean.GoldieQuotient
