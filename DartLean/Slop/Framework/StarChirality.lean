module

public import DartLean.RingProperty
public import Mathlib.Algebra.Star.Basic

/-! # Involutive rings are left-right symmetric

Involutive rings are left-right symmetric for every `RingProperty`.
-/

@[expose] public section

universe u

namespace DartLean

namespace RingProperty

/-- **A ring carrying an involution is left-right symmetric for every `RingProperty`.**

If `R` has a `StarRing` structure (an involutive anti-automorphism — DART's `PROP_000163`), then
`starRingEquiv : R ≃+* Rᵐᵒᵖ` is a genuine ring isomorphism, so `RingProperty.well_defined`
carries `P.left R = P.toPred R` to `P.right R = P.toPred Rᵐᵒᵖ` and back.  This is the standard
"the opposite of a `*`-ring is itself" argument, and it settles the right-hand cell of every
chiral DART property for such a ring — positively *and* negatively.

Compare `left_iff_right_of_isMulCommutative`, the commutative special case. -/
theorem left_iff_right_of_starRing {P : RingProperty.{u}} {R : Type u} [Ring R]
    (st : StarRing R) : P.left R ↔ P.right R :=
  let _ := st
  ⟨fun h ↦ P.well_defined (starRingEquiv (R := R)) h,
   fun h ↦ P.well_defined (starRingEquiv (R := R)).symm h⟩

theorem right_of_starRing {P : RingProperty.{u}} {R : Type u} [Ring R] (st : StarRing R)
    (h : P.left R) : P.right R :=
  (left_iff_right_of_starRing st).mp h

theorem not_right_of_starRing {P : RingProperty.{u}} {R : Type u} [Ring R] (st : StarRing R)
    (h : ¬ P.left R) : ¬ P.right R :=
  fun hr ↦ h ((left_iff_right_of_starRing st).mpr hr)

end RingProperty

end DartLean
