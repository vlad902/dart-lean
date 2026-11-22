module

public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_50.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000102`: "ring is semiperfect ===> ring is semiregular".

`P_25` (semiperfect) is `IsArtinianRing (R ⧸ J(R)) ∧ lift/rad`; `P_50` (semiregular) is
`lift/rad ∧ (R ⧸ J(R)` von Neumann regular`)`. The lift/rad conjunct is shared verbatim, so the
content is: `R ⧸ J(R)` is semiprimitive (`Ring.jacobson_quotient_jacobson`), hence Artinian makes
it semisimple (`IsArtinianRing.isSemisimpleRing_iff_jacobson`), and semisimple rings are von
Neumann regular. -/
@[dart_ring_theorem]
theorem T_102 : P_25 R → P_50 R := by
  dsimp [P_25, P_50, P_14, P_24, P25.LiftRad, P50.LiftRad]
  rintro ⟨hart, hlift⟩
  refine ⟨hlift, ?_⟩
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  exact isVonNeumannRegular_of_isSemisimpleRing _

end DartLean
