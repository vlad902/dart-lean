module

public import DartLean.Slop.RingProperties.P_50.Def
public import DartLean.Slop.RingProperties.P_26.Def
public import DartLean.Slop.RingProperties.P_31.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000132`: "ring is semiregular `<==>` ring is lift/rad AND ring is top regular".

`P_50` ("semiregular") is defined here as `LiftRad R ∧ P_14 (R ⧸ J(R))`, i.e. exactly
"idempotents lift modulo the Jacobson radical" together with "`R ⧸ J(R)` is von Neumann
regular". The second conjunct *is* `P_31` ("top regular") on the nose. The first conjunct is
`P_26` ("lift/rad") up to the trivial reformulation of quantifying over an element `x : R` whose
class is idempotent versus quantifying over an idempotent `e'` of the quotient — the two match
via surjectivity of `Ideal.Quotient.mk`. -/
@[dart_ring_theorem]
theorem T_132 : P_50 R ↔ P_26 R ∧ P_31 R := by
  dsimp [P_50, P_26, P_31, P50.LiftRad]
  refine and_congr_left (fun _ ↦ ⟨fun h e' he' ↦ ?_, fun h x hx ↦ ?_⟩)
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e'
    exact h x he'
  · exact h _ hx

end DartLean
