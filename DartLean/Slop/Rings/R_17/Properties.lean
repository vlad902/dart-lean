module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_17.Def
public import DartLean.Slop.Framework.CountabilityTools
public import Mathlib.FieldTheory.AlgebraicClosure
public import DartLean.Slop.Fields.OrderedFieldProperties
public import Mathlib.Algebra.Order.Field.Subfield

@[expose] public section

/-! # `R_17`: ring-property facts

Proofs of `P_m` facts about `R_17` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- The constructible numbers form a **Euclidean field**: they are a subfield of `ℝ`, hence an
ordered field, and by construction (`R_17_subfield_mem_constructibleSubfields`) they are closed
under square roots of their nonnegative elements.

DART's reason reads "since the constructible numbers are quadratically closed"; that wording is
loose — `R_17` is correctly recorded as *not* quadratically closed (`PROP_000057`, see
`not_P_57_R_17`, since `-1` is not a square in an ordered field).  The intended meaning is closure
under square roots of *nonnegative* elements, which is exactly `P_56`. -/
@[dart_ring_property]
theorem P_56_R_17 : P_56 R_17 :=
  P_56_of_isStrictOrderedRing ↥R_17_subfield fun x hx => by
    have hx' : (0 : ℝ) ≤ (x : ℝ) := hx
    refine ⟨⟨Real.sqrt (x : ℝ),
      R_17_subfield_mem_constructibleSubfields (x : ℝ) x.property hx'⟩, ?_⟩
    exact Subtype.ext (by simpa using (Real.mul_self_sqrt hx').symm)

end

section

/-- The real algebraic numbers, as a subfield of `ℝ`. -/
noncomputable def algClosureQR : Subfield ℝ := (algebraicClosure ℚ ℝ).toSubfield

theorem mem_algClosureQR {x : ℝ} : x ∈ algClosureQR ↔ IsAlgebraic ℚ x :=
  mem_algebraicClosure_iff

/-- The real algebraic numbers form a sqrt-closed subfield of `ℝ`: if `x` is algebraic and
`0 ≤ x`, then `√x` is algebraic because `(√x)² = x` (`IsAlgebraic.of_pow`). -/
theorem algClosureQR_mem_constructibleSubfields :
    algClosureQR ∈ constructibleSubfields := by
  intro x hx hx0
  rw [mem_algClosureQR] at hx ⊢
  refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
  rwa [Real.sq_sqrt hx0]

/-- The real algebraic numbers are countable: an algebraic extension of the countable field
`ℚ` (`countable_of_isAlgebraic`). -/
theorem countable_algClosureQR : Countable algClosureQR := by
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℝ) := algebraicClosure.isAlgebraic ℚ ℝ
  exact countable_of_isAlgebraic ℚ (algebraicClosure ℚ ℝ)

/-- DART records `PROP_000149` (countable) as **true** for `RING_000017` (the field of
constructible numbers).  `R_17` is defined as the *smallest* sqrt-closed subfield of `ℝ`, and the
real algebraic numbers form one such subfield, so `R_17 ≤ algClosureQR`; the latter is countable
because it is algebraic over `ℚ`.

This proof uses only the `sInf` definition of `R_17_subfield` (its minimality), not any
generating/tower description; `R_17_card_eq` in `Rings/R_17/Dimension.lean` is in turn derived
from it. -/
@[dart_ring_property]
theorem P_149_R_17 : P_149 R_17 := by
  dsimp [P_149, R_17]
  have hle : R_17_subfield ≤ algClosureQR :=
    sInf_le algClosureQR_mem_constructibleSubfields
  have hc := countable_algClosureQR
  exact Function.Injective.countable
    (f := fun x : R_17_subfield => (⟨(x : ℝ), hle x.property⟩ : algClosureQR))
    (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))

end

end DartLean
