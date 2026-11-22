module

public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000575`: *"ring is not nonzero socle on the right `===>` ring is simple-injective
on the right."*

**This rule is degenerate (vacuously true), not real content.** DART's hypothesis is recorded as
`lacks` `PROP_000100`, so it is negated: `¬ P_100.left R`, i.e. `socle R = ⊥`. The conclusion
`P_107` (simple-injective) quantifies over pairs `(T, f)` with `T` an ideal, `f : T →ₗ[R] R` and
`LinearMap.range f` *simple*. But a simple submodule of `R` is by definition one of the ideals
whose supremum is the socle, so it is `≤ socle R = ⊥`, contradicting the nontriviality built into
`IsSimpleModule`. Hence there is **no** such pair `(T, f)` at all and the conclusion holds with
an empty quantifier — nothing about extension of homomorphisms is ever proved.

Handedness: both terms are DART-right, uniformly one-sided, so per this repo's settled
left-handed convention we state the `.left` version; the right-handed fact is the same theorem
instantiated at `Rᵐᵒᵖ`.

DART accuracy: unlike the closely related `LOG_000156` (false
for the zero ring), this rule needs **no** extra hypothesis — the zero ring satisfies it, since
`socle 0 = ⊥` and `P_107.left 0` also holds vacuously. The rule is accurate but empty. -/
@[dart_ring_theorem]
theorem T_575 : ¬ P_100.left R → P_107.left R := by
  dsimp [P_100, P_107]
  intro h T f hsimple
  rw [not_not] at h
  exact absurd (le_bot_iff.mp (h ▸ TauCeti.le_socle hsimple))
    (isSimpleModule_iff_isAtom.mp hsimple).1

end DartLean
