module

public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_26.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000103`: "ring is semiperfect <==> ring is lift/rad AND ring is semilocal".

`P_25` ("semiperfect") is *defined* in this repo as the conjunction of `P_24` ("semilocal",
`IsArtinianRing (R ⧸ J(R))`) and its own copy `P25.LiftRad` of the lift/rad condition, so the
content of this rule is that `P25.LiftRad R` (phrased as: every `x : R` whose class is idempotent
has an idempotent lift) agrees with `P_26` (phrased as: every idempotent *of the quotient* is hit
by an idempotent of `R`). These are interchangeable because `Ideal.Quotient.mk` is surjective. -/
@[dart_ring_theorem]
theorem T_103 : P_25 R ↔ P_26 R ∧ P_24 R := by
  dsimp [P_24, P_25, P_26, P25.LiftRad]
  constructor
  · rintro ⟨hart, hlift⟩
    refine ⟨fun e' he' ↦ ?_, hart⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e'
    exact hlift x he'
  · rintro ⟨hlift, hart⟩
    exact ⟨hart, fun x hx ↦ hlift _ hx⟩

end DartLean
