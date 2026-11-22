module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Analysis.Real.Sqrt
public import DartLean.Attributes
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

namespace DartLean

/-! # `RING_000017`: the field of constructible numbers

DART's `RING_000017` is the "quadratic closure of the rational numbers `R_2` inside the real
numbers `R_3`. Characterized by ruler-and-compass construction."

Straightedge-and-compass constructibility is not formalized geometrically here; `Topology.IsConstructible`
(`Mathlib.Topology.Constructible`) is an unrelated notion (the patch topology on `Spec R`).

There is a standard purely-algebraic characterization of the constructible numbers that is
provably equivalent to the geometric ruler-and-compass one (e.g. Cox, *Galois Theory*, 2nd ed.,
§10.1; Hartshorne, *Geometry: Euclid and Beyond*, Ch. 4), and is used directly as the *definition*
in a number of textbooks: **the constructible numbers form the smallest subfield of `ℝ` that is
closed under taking square roots of its nonnegative elements.** That is the encoding used here —
`R_17` is realized as `sInf` of the set of subfields of `ℝ` closed under `Real.sqrt` on
nonnegative elements, matching DART's "quadratic closure of `ℚ` inside `ℝ`" phrasing (every
subfield closed under square roots automatically contains `ℚ`, since it contains `0` and `1` and
is closed under the field operations).

This does *not* reprove the classical theorem that this algebraic closure condition is equivalent
to actual ruler-and-compass constructibility (that equivalence is a real theorem — one direction
is an induction on the geometric construction steps showing every constructible point's
coordinates lie in a tower of quadratic extensions of `ℚ`; the other direction exhibits explicit
ruler-and-compass constructions for `+`, `-`, `*`, `⁻¹`, and `√`). Only the algebraic side is
formalized, per DART's own alternate phrasing ("quadratic closure of `ℚ`").
-/

/-- Subfields of `ℝ` closed under `Real.sqrt` of their nonnegative elements. `R_17` is defined as
the intersection (`sInf`) of this family — the smallest subfield of `ℝ` closed under square
roots, i.e. the field of constructible numbers. -/
def constructibleSubfields : Set (Subfield ℝ) :=
  {K : Subfield ℝ | ∀ x ∈ K, 0 ≤ x → Real.sqrt x ∈ K}

/-- The subfield of `ℝ` of constructible numbers, as the intersection of every subfield of `ℝ`
closed under square roots of nonnegative elements (`⊤ : Subfield ℝ`, i.e. all of `ℝ`, is one such
subfield, so this family is nonempty and the intersection is a proper, well-defined subfield —
not `⊤` itself, since e.g. `Real.sqrt 2` needs a nontrivial witness to exclude it, but that is not
needed for well-definedness of `sInf`, only for `R_17 ≠ ℝ`, which is not needed here). -/
noncomputable def R_17_subfield : Subfield ℝ := sInf constructibleSubfields

/-- `R_17_subfield` is itself closed under square roots of nonnegative elements — i.e. it
belongs to the family it is the infimum of. This is what makes `R_17_subfield` the constructible
numbers and not some smaller, non-sqrt-closed intersection: intersecting a family of sqrt-closed
subfields stays sqrt-closed, since membership in an `sInf` is exactly membership in every member of
the family (`Subfield.mem_sInf`). -/
theorem R_17_subfield_mem_constructibleSubfields :
    R_17_subfield ∈ constructibleSubfields := by
  intro x hx hx0
  rw [R_17_subfield, Subfield.mem_sInf] at hx ⊢
  intro K hK
  exact hK x (hx K hK) hx0

/-- DART's `RING_000017`: the field of constructible numbers, i.e. the quadratic closure of `ℚ`
inside `ℝ`. See `constructibleSubfields`/`R_17_subfield` above for the encoding. -/
@[implicit_reducible]
def R_17 : Type := R_17_subfield

noncomputable instance : Field R_17 := by unfold R_17; infer_instance

noncomputable instance : Nontrivial R_17 := by unfold R_17; infer_instance

attribute [dart_ring] R_17

end DartLean
