module

public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000060`: "ring is semihereditary on the right ===> ring is coherent on the right".

Per this repo's left-handed convention both sides are read on the left: every finitely generated
left ideal being projective (`P_71`) implies every finitely generated left ideal is finitely
presented (`P_87`). The content is the standard fact that a finitely generated projective module
is finitely presented (`Module.finitePresentation_of_projective`); the finite generation of the
ideal `I` as a submodule of `R` is upgraded to `Module.Finite R I` via `Submodule.fg_top`. -/
@[dart_ring_theorem]
theorem T_60 : P_71.left R → P_87.left R := by
  dsimp [P_71, P_87, RingProperty.left]
  intro h I hI
  have _ : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  have _ : Module.Projective R I := h I hI
  exact Module.finitePresentation_of_projective R I

end DartLean
