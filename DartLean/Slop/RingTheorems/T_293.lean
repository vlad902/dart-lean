module

public import DartLean.Slop.RingProperties.P_124.Def
public import DartLean.RingProperties.P_8.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000293`: "ring is atomic domain ===> ring is domain".

**Definitional, not mathematical.** `P_124` (atomic domain) is stated as
`IsDomain R ∧ (every nonzero nonunit is a finite product of irreducibles)` inside the
`.ofCommRingProperty` wrapper, and `P_8` is `IsDomain R`, so the proof is the projection onto the
first conjunct (after discarding the commutativity witness `.ofCommRingProperty` bundles). The
rule carries no content under our encoding — it is true because "atomic domain" was formalized
as a conjunction that literally contains "domain", which is also how the informal definition
reads. -/
@[dart_ring_theorem]
theorem T_293 : P_124 R → P_8 R := by
  dsimp [P_124, P_8]
  rintro ⟨_, hdom, -⟩
  exact hdom

end DartLean
