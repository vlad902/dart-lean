module

public import Mathlib.RingTheory.Algebraic.Cardinality

@[expose] public section

namespace DartLean

/-! # Universe-polymorphic countability of algebraic extensions

`DartLean/Slop/Framework/CountabilityTools.lean`'s `countable_of_isAlgebraic` is stated for `Type 0` only, which is
enough for most rings but not for the universe-polymorphic ones (`RING_000109` is built over
`AlgebraicClosure (ULift.{u} (ZMod 2))`).  Mathlib's underlying bound
`Algebra.IsAlgebraic.lift_cardinalMk_le_max` is already universe-polymorphic, so the general
statement costs nothing.
-/

/-- **An algebraic extension of a countable domain is countable**, with the base ring and the
extension in arbitrary (independent) universes. -/
theorem countable_of_isAlgebraic_univ (R : Type v) (L : Type u) [CommRing R] [IsDomain R]
    [CommRing L] [IsDomain L] [Algebra R L] [Module.IsTorsionFree R L] [Algebra.IsAlgebraic R L]
    [Countable R] : Countable L := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine Cardinal.lift_le_aleph0.{u, v}.mp ?_
  refine (Algebra.IsAlgebraic.lift_cardinalMk_le_max R L).trans ?_
  simp [Cardinal.lift_le_aleph0]

end DartLean
