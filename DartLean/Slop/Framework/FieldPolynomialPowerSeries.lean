module

public import DartLean.RingMetaProperty

@[expose] public section

universe u

namespace DartLean

/-! # `MP_12`/`MP_14` are refuted for *every* field-shaped property

Neither `R[X]` nor `R⟦X⟧` is ever a field: `X` is a nonzero non-unit in both (its constant
coefficient is `0`, and constant coefficients are multiplicative).  Consequently **any** DART
property `P` whose predicate forces `IsField` — i.e. anything built with
`SymmetricRingProperty.ofFieldProperty`, which literally wraps `∃ (h : IsField R), pred R` — fails
both `MP_12` (polynomial rings) and `MP_14` (power series rings) as soon as *some* ring satisfies
`P` at all.  No property-specific counterexample search is needed: the witness for
`MP_1`/`MP_2`/`MP_7` refutations (a field in `Type u` satisfying `pred`) is reused verbatim.

This is the `MP_12`/`MP_14` companion of `FieldMetaProperty.lean`'s `MP_4_of_isField` and
`NoncommutativeMatrixMorita.lean`'s `not_MP_1_of_isField`/`not_MP_2_of_isField`.

DART-unrecorded infrastructure. -/

/-- `R⟦X⟧` is never a field, for **any** ring `R` (no commutativity, no nontriviality).  Mathlib
has `PowerSeries.not_isField` only for `[CommRing A]`; this version avoids the `CommRing`
instance diamond that would otherwise arise from feeding `IsField.toField` back into the
`PowerSeries` ring structure, and mirrors Mathlib's `Polynomial.not_isField` (already stated for a
general `[Ring R]`).

Proof: if `R⟦X⟧` were a field it would be nontrivial, hence so is `R` (a subsingleton `R` makes
`R⟦X⟧` subsingleton by `PowerSeries.ext`); then `X ≠ 0` would have an inverse `p`, and applying
`constantCoeff` to `X * p = 1` gives `0 * constantCoeff p = 1`, i.e. `0 = 1` in `R`. -/
theorem powerSeries_not_isField (R : Type u) [Ring R] : ¬ IsField (PowerSeries R) := by
  intro h
  have hnt : Nontrivial (PowerSeries R) := ⟨h.exists_pair_ne⟩
  have hR : Nontrivial R := by
    rcases subsingleton_or_nontrivial R with hs | hn
    · exact absurd (⟨fun a b => PowerSeries.ext fun n => Subsingleton.elim _ _⟩ :
        Subsingleton (PowerSeries R)) (not_subsingleton_iff_nontrivial.2 hnt)
    · exact hn
  obtain ⟨p, hp⟩ := h.mul_inv_cancel (PowerSeries.X_ne_zero (R := R))
  have hc := congrArg (PowerSeries.constantCoeff (R := R)) hp
  simp at hc

/-- **`MP_12` (polynomial rings) for a property that forces `IsField`.**  Given any witness ring
`W` with `P.left W`, `MP_12 P` would supply `P.left W[X]`, hence `IsField W[X]`, contradicting
`Polynomial.not_isField`.  For a `SymmetricRingProperty.ofFieldProperty` the `hfield` argument is
just `fun h ↦ h.1`. -/
theorem not_MP_12_of_isField {P : RingProperty}
    (hfield : ∀ {R : Type u} [Ring R], P.left R → IsField R)
    {W : Type u} [Ring W] (hW : P.left W) : ¬ MP_12 P := by
  intro h12
  dsimp [MP_12] at h12
  exact Polynomial.not_isField W (hfield (h12 hW))

/-- **`MP_14` (power series rings) for a property that forces `IsField`.**  Same argument as
`not_MP_12_of_isField`, using `powerSeries_not_isField`. -/
theorem not_MP_14_of_isField {P : RingProperty}
    (hfield : ∀ {R : Type u} [Ring R], P.left R → IsField R)
    {W : Type u} [Ring W] (hW : P.left W) : ¬ MP_14 P := by
  intro h14
  dsimp [MP_14] at h14
  exact powerSeries_not_isField W (hfield (h14 hW))

end DartLean
