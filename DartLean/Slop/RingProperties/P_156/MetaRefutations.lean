module

public import DartLean.Slop.Rings.R_163.PowerSeries
public import DartLean.Slop.Rings.R_100156.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Triangular.TriangularCorner
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import DartLean.Slop.Framework.RingRelationMeta
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written refutations for `P_156` -/

namespace DartLean

/-- DaRT: `PROP_000156` (McCoy) does not satisfy `METAPROP_000014` (power series), witnessed by
`RING_000163`: right McCoy (`P_156_right_R_163`) while `R_163⟦t⟧` is not right McCoy
(`DartLean.not_P_156_right_powerSeries_R_163_aux`). Uses the right-sided refutation. -/
@[dart_metaproperty]
theorem not_MP_14_P_156.{u} : ¬ MP_14.{u} P_156 :=
  (show PowerSeriesOf (PowerSeries R_163) R_163 from ⟨RingEquiv.refl _⟩).not_MP_14_right
    (P156.of_ringEquiv (RingEquiv.op ULift.ringEquiv.symm) P_156_right_R_163)
    (fun h => DartLean.not_P_156_right_powerSeries_R_163_aux (P156.of_ringEquiv (RingEquiv.op ULift.ringEquiv) h))

/-- DaRT-unrecorded: `PROP_000156` (McCoy) does not satisfy `METAPROP_000007` (corners).
Witness (right-handed): `W = [[R_113, 𝔽₂], [0, 𝔽₂[t]/(t²)]]` (`R_100156`), with `R_113`
acting on `𝔽₂` through its augmentation and `t` acting as `0`, is right McCoy
(`R_100156.P_156_right_W`), while its corner `E₁₁ W E₁₁ ≅ R_113` is not right McCoy
(`not_P_156_right_R_113`, Nielsen, *Semi-commutativity and the McCoy condition*, J. Algebra 298
(2006) 134–141). -/
@[dart_metaproperty]
theorem not_MP_7_P_156.{u} : ¬ MP_7.{u} P_156 :=
  (Triangular.cornerOf_A (A := R_113) (B := R_100156.DB) (N := R_100156.AugN)).not_MP_7_right
    (P156.of_ringEquiv (RingEquiv.op ULift.ringEquiv.symm) R_100156.P_156_right_W)
    (fun h => not_P_156_right_R_113 (P156.of_ringEquiv (RingEquiv.op ULift.ringEquiv) h))

end DartLean
