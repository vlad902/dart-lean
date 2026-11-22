module

public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.Rings.R_100071.Def
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import DartLean.Slop.RingProperties.P_171.Def
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.RingProperties.P_170.Meta
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Inv
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written refutations for `P_171` -/

namespace DartLean

open LocNonLocal in
/-- DaRT-unrecorded: `PROP_000171` does not satisfy `METAPROP_000009` (localization).
`R = k⟦x⟧⟦y⟧` is complete Noetherian local, hence linearly compact (`T_536`); `T = k⟦x⟧⟦y⟧[1/(x+y)]`
(`LocNonLocal.NLWitness`) would then be semiperfect (`T_521`), but it is a non-local domain.
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_171.{u} : ¬ MP_9.{u} P_171 :=
  fun h => not_P_171_nlWitness (h (Submonoid.powers nlS) (P_171_base NLBase))

/-- DaRT-unrecorded: `PROP_000171` does not satisfy `METAPROP_000014` (power series), same
witness as `not_MP_14_P_170` (the Hahn valuation ring `O` is commutative and linearly compact,
`O⟦X⟧` is not linearly compact).  Engine: `DartLean/Slop/Rings/R_100071/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_14_P_171.{u} : ¬ MP_14.{u} P_171 := fun h =>
  R_100071.not_P_171_left_powerSeries_hahnO (ULift.{u} ℚ)
    (h (R_100071.P_171_left_hahnO (ULift.{u} ℚ)))

section

universe u

@[dart_metaproperty]
theorem not_MP_6_P_171 : ¬ MP_6.{u} P_171 :=
  not_MP_6_of_booleanWitness (P := P_171)
    (⟨inferInstance, P_170_of_finite (R := F2Witness.{u})⟩ : P_171.left F2Witness.{u})
    (fun h => DartLean.not_P_170_left_booleanWitness (h.2 : P_170.left BooleanWitness.{u}))

end

/-- **`MP_11` ("is local") is FALSE for `P_171`.** DaRT-unrecorded. Boolean-witness engine
(`not_MP_11_of_boolean_witness`): every stalk of `BooleanWitness` is a field, and every field has
`P_171` (`P_171_of_isField`), but `∏_ℕ 𝔽₂` is not a maximal ring (linearly compact ⟹ finite uniform
dimension, `T_522`/`T_520`). -/
@[dart_metaproperty]
theorem not_MP_11_P_171.{u} : ¬ MP_11.{u} P_171 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean (fun hK => P_171_of_isField hK)
    not_P_171_booleanWitness

end DartLean
