module

public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_34.Meta
public import DartLean.Slop.Framework.RingRelationMeta
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written refutations for `P_34` -/

namespace DartLean

section

universe u

/-- **Arbitrary products — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_6_P_34 : ¬ MP_6.{u} P_34 := fun h =>
  not_P_34_UTProd.{u} (h UpperTri.UTFactor.{u} fun _ => P_34_UT _ (by omega) _)

end

end DartLean
