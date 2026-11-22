module

public import DartLean.Slop.Rings.R_96.Properties
public import DartLean.Slop.Rings.R_100103.CenterIntExchange
public import DartLean.Slop.Rings.R_1.Properties
public import DartLean.Slop.Rings.R_61.LocalizationAwayX
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Products.EvConstCompletion
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_48.ULift

@[expose] public section

/-! # Hand-written refutations for `P_48` (I_0) -/

namespace DartLean

/-- `PROP_000048` (I_0) does not pass to the centre (`METAPROP_000010`). Witness:
`CenterTopRegular.RR` has `P_48` (`R_100103.P_48_RR`), and its centre is `ℤ = R_1`
(`CenterTopRegular.centerEquiv`), which does not (`not_P_48_R_1`). -/
@[dart_metaproperty]
theorem not_MP_10_P_48.{u} : ¬ MP_10.{u} P_48 :=
  R_100103.not_MP_10_of_RR (P_48.ulift_iff.mpr R_100103.P_48_RR)
    (fun h => not_P_48_R_1 (P_48.ulift_iff.mp h))

/-- **`MP_11` (locality) fails for `P_48`**, DART-unrecorded.  Every commutative local
ring has `P_48` (local ⟹ semiperfect ⟹ `I_0`: `T_96`, `T_100002`), so all stalks of `ℤ` (`ℤ_(p)`, `ℚ`) have it, but `ℤ = R_1` does not
(`not_P_48_R_1`).  Engine: `not_MP_11_of_forall_isLocalRing` (`LocalStalkEngines.lean`). -/
@[dart_metaproperty]
theorem not_MP_11_P_48.{u} : ¬ MP_11.{u} P_48 :=
  not_MP_11_of_forall_isLocalRing (B := ULift.{u} R_1)
    (fun A _ _ => (T_100002.mpr (T_96 (show P_23 A from (inferInstance : IsLocalRing A)))).1)
    (fun h => not_P_48_R_1 (P_48.ulift_iff.mp h))

end DartLean
