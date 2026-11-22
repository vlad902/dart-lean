module

public import DartLean.RingProperties.P_54.Def
public import DartLean.RingProperties.P_59.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000333`: "ring is Pythagorean field ===> ring is field".

**This rule is vacuous under our encoding.** `P_59` (Pythagorean field) is stated with
`SymmetricRingProperty.ofFieldProperty`, which already bundles an `IsField R` witness alongside
the sum-of-squares condition `∀ x y, ∃ z, x * x + y * y = z * z`; and `P_54` is exactly
`IsField R`. So the theorem is the first projection of `P_59`'s existential — the
sum-of-squares content is never used.

That is faithful to DART, where "Pythagorean field" is `commutative_only` and a *field*
property by definition, so the implication is a definitional containment there too rather than
a mathematical fact. It is recorded here because DART's rule table lists it, not because it
carries information: the sum-of-squares condition alone (over a bare `Ring R`) would *not*
imply `IsField R`, so nothing weaker is provable. -/
@[dart_ring_theorem]
theorem T_333 : P_59 R → P_54 R := by
  dsimp [P_59, P_54]
  rintro ⟨hi, -⟩
  exact hi

end DartLean
