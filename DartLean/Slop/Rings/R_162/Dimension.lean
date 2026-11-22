module

public import DartLean.Slop.BaerStar.DimensionGlue
public import DartLean.Slop.Rings.R_162.BaerStar

@[expose] public section

/-! # The dimension function of `R_162`'s AW\*-factor `S`

For DaRT's `RING_000162` parameter `prm : R_162.Param` (an AW\*-factor of type II_f), the algebra
`prm.S` satisfies Berberian's §19 hypotheses `DimensionAxioms` (`DimensionAxioms.of_axiomH`:
Baer, axiom H, no abelian projections, every projection finite (Kaplansky p. 240), and `0, 1`
the only central projections (factor)), hence carries a dimension function
`R_162.Param.dim : DimensionFunction prm.S` (Berberian 19.2, 19.4, factor case).
-/

namespace DartLean

open BaerStar Kaplansky

namespace R_162.Param

variable (prm : R_162.Param)

/-- Berberian's §19 hypotheses hold in `S`. -/
theorem dimensionAxioms : DimensionAxioms prm.S :=
  DimensionAxioms.of_axiomH prm.isBaerStarRing prm.axiomH prm.noAbelianProj
    (fun _ f he hf hle hequiv =>
      (isFiniteProjection_of_isFiniteAWStar prm.finite he).2 f hf hequiv hle)
    (fun _ hu huc => eq_zero_or_eq_one_of_isFactor prm.factor hu huc)

/-- The (scalar-valued) dimension function of the finite AW\*-factor `S` (Berberian §19). -/
noncomputable def dim : DimensionFunction prm.S := prm.dimensionAxioms.dimensionFunction

end R_162.Param

end DartLean
