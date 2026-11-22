module

public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.Rings.R_100164.Def
public import DartLean.Slop.RingProperties.P_34.Meta
public import DartLean.Slop.Framework.RingRelationMeta
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written refutations for `P_34` -/

namespace DartLean

/-- DaRT-unrecorded: `PROP_000034` (2-primal) does not satisfy `METAPROP_000014` (power series).
Witness `R_100164.R = 𝔽₂ · 1 ⊕ ⨁_d J(UT_{d+1}(𝔽₂))` (every prime completely prime), whose
power series ring has two square-zero elements with non-nilpotent sum. Cf. G. Marks, *Direct
product and power series formations over 2-primal rings*, Advances in Ring Theory (Birkhäuser
1997) 239–245, Example 2 (a different base ring). -/
@[dart_metaproperty]
theorem not_MP_14_P_34.{u} : ¬ MP_14.{u} P_34 :=
  (show PowerSeriesOf (PowerSeries R_100164.R) R_100164.R from ⟨RingEquiv.refl _⟩).not_MP_14
    (P_34.ulift_iff.mpr R_100164.P_34_R)
    (fun h => R_100164.not_P_34_powerSeries (P_34.ulift_iff.mp h))

section

universe u

/-- **Arbitrary products — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_6_P_34 : ¬ MP_6.{u} P_34 := fun h =>
  not_P_34_UTProd.{u} (h UpperTri.UTFactor.{u} fun _ => P_34_UT _ (by omega) _)

end

end DartLean
