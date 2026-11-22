module

public import Mathlib.RingTheory.SimpleRing.Basic

@[expose] public section

universe u v

namespace DartLean

/-! # Refuting simplicity from a ring homomorphism with a nonzero proper kernel

`IsSimpleRing R` is `IsSimpleOrder (TwoSidedIdeal R)`, so a single ring hom `f : R →+* S` with
`S` nontrivial and *some* nonzero element in `ker f` already refutes it: `ker f` is a two-sided
ideal, it is not `⊥` (it contains that element) and not `⊤` (it misses `1`, because `f 1 = 1 ≠ 0`).

This is the cheapest generic `PROP_000003` refuter: for a monoid/group ring it is applied to the
augmentation, for a graded ring to the projection onto degree `0`, for a quotient to the residue
map. -/

/-- **A ring admitting a homomorphism to a nontrivial ring with a nonzero kernel element is not
simple.** -/
theorem not_isSimpleRing_of_ringHom {R : Type u} {S : Type v} [Ring R] [Ring S] [Nontrivial S]
    (f : R →+* S) {x : R} (hx : x ≠ 0) (hfx : f x = 0) : ¬ IsSimpleRing R := by
  intro hsimple
  rcases IsSimpleRing.injective_ringHom_or_subsingleton_codomain f with hinj | hsub
  · exact hx (hinj (by rw [hfx, map_zero]))
  · exact (not_subsingleton S) hsub

end DartLean
