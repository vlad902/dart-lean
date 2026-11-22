module

public import DartLean.Slop.Rings.R_199.Def

@[expose] public section

namespace DartLean

/-! # DART `RING_000201`: `R_199[Y] = M₂(ℍ[X])[Y]`

DART: *the ring is `S[Y]` where `S = R_199`*, and `R_199 = M₂(ℍ[X])` (`R_198 = ℍ[X]`).

The name DART gives it — *"Non-IC polynomial ring over an IC ring"* — records the point of the
example: `R_199` is an IC ring (`PROP_000158`, internal cancellation) while `R_199[Y]` is not.
`Polynomial.semiring`/`Polynomial.ring` work over an arbitrary (noncommutative) ring, so the type
itself is off-the-shelf.

DART's recorded subsets for this ring are the left and right singular ideals, both `{0}`; neither
has a `DartLean/Ring.lean` helper (and both are *derived* entries in DART — "ring is nonsingular"),
so they are not restated here. -/

/-- DART `RING_000201`: `R_199[Y]`. -/
@[implicit_reducible]
def R_201 := Polynomial R_199

noncomputable instance : Ring R_201 := inferInstanceAs (Ring (Polynomial R_199))

instance : Nontrivial R_201 := inferInstanceAs (Nontrivial (Polynomial R_199))

attribute [dart_ring] R_201

end DartLean
