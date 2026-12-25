module

public import DartLean.Slop.Products.EventuallyPeriodic
public import DartLean.Attributes
public import Mathlib.Algebra.Ring.Rat

@[expose] public section

/-! # DART `RING_000227`: periodic sequences over `ℚ`

DART's description: *"`R` is the subring of `∏_{i=0}^∞ ℚ` consisting of elements such that there
exists a positive integer `n` such that `a_{n+i} = a_i` for all nonnegative integers `i`."* -/

namespace DartLean

/-- DART `RING_000227`: the periodic rational sequences. -/
@[implicit_reducible]
def R_227 := ↥(PeriodicSeq ℚ)

instance : CommRing R_227 := inferInstanceAs (CommRing ↥(PeriodicSeq ℚ))

instance : Nontrivial R_227 := inferInstanceAs (Nontrivial ↥(PeriodicSeq ℚ))

attribute [dart_ring] R_227

end DartLean
