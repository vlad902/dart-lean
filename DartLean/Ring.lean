module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.Ring.Defs
public import DartLean.Attributes -- shake: keep

@[expose] public section

namespace DartLean

abbrev units (R) [Ring R] : Set R := { x : R | IsUnit x }
abbrev zeroDivisors (R) [Ring R] : Set R := { r : R | r ∉ nonZeroDivisors R }
abbrev idempotents (R) [Ring R] : Set R := { r : R | IsIdempotentElem r }
abbrev nilpotents (R) [Ring R] : Set R := { r : R | IsNilpotent r }

end DartLean
