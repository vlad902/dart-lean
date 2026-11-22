module

public import DartLean.Slop.RingProperties.P_15.Def
public import DartLean.RingProperties.P_71.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000141`: "ring is semi free ideal ring ===> ring is semihereditary on the left and
right".

`P_15` (semifir) says every finitely generated ideal is *free* (plus invariant basis number);
`P_71` (semihereditary) says every finitely generated ideal is *projective*. Free modules are
projective (`Module.Projective.of_free`), so the implication is immediate — the IBN half of `P_15`
is not needed.

Stated for the left-handed reading of `P_71` per this repo's convention; the right-handed version
follows by instantiating at `Rᵐᵒᵖ`, using that `P_15` is symmetric. -/
@[dart_ring_theorem]
theorem T_141 : P_15 R → P_71.left R ∧ P_71.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_15, P_71]
  intro h I hI
  have : Module.Free R I := h.1 I hI
  infer_instance

end DartLean
