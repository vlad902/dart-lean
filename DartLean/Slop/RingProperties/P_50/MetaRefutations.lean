module

public import DartLean.Slop.RingProperties.P_50.Def
public import DartLean.Slop.Rings.R_100103.CenterIntExchange
public import DartLean.Slop.Rings.R_1.Properties
public import DartLean.Slop.Rings.R_61.LocalizationAwayX
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Framework.LocalStalkEngines
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # Hand-written refutations for `P_50` (semiregular) -/

namespace DartLean

/-- `PROP_000050` (semiregular) does not pass to the centre (`METAPROP_000010`). Witness:
`CenterTopRegular.RR` has `P_50` (`R_100103.P_50_RR`), and its centre is `ℤ = R_1`
(`CenterTopRegular.centerEquiv`), which does not (`not_P_50_R_1`). -/
@[dart_metaproperty]
theorem not_MP_10_P_50.{u} : ¬ MP_10.{u} P_50 :=
  R_100103.not_MP_10_of_RR (P_50.ulift_iff.mpr R_100103.P_50_RR)
    (fun h => not_P_50_R_1 (P_50.ulift_iff.mp h))

/-- DaRT-unrecorded: `PROP_000050` does not satisfy `METAPROP_000009` (localization).
`R_61 = ℚ[X, Y]_{(X, Y)}` is local, so it has `P_50`; its localization `T = R_61[1/x]`
(`LocR61.T61`) does not: `T ⧸ J(T)` is not von Neumann regular (`LocR61.not_P_31_T61`, then `T_132`).
Engine: `DartLean/Slop/Rings/R_61/LocalizationAwayX.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_50.{u} : ¬ MP_9.{u} P_50 :=
  LocR61.localizationOf.not_MP_9 (P_50.ulift_iff.mpr LocR61.P_50_R_61')
    (fun h => LocR61.not_P_50_T61 (P_50.ulift_iff.mp h))

/-- **`MP_11` (locality) fails for `P_50`**, DART-unrecorded.  Every commutative local
ring has `P_50` (local ⟹ semiperfect ⟹ semiregular: `T_96`, `T_102`), so all stalks of `ℤ` (`ℤ_(p)`, `ℚ`) have it, but `ℤ = R_1` does not
(`not_P_50_R_1`).  Engine: `not_MP_11_of_forall_isLocalRing` (`LocalStalkEngines.lean`). -/
@[dart_metaproperty]
theorem not_MP_11_P_50.{u} : ¬ MP_11.{u} P_50 :=
  not_MP_11_of_forall_isLocalRing (B := ULift.{u} R_1)
    (fun A _ _ => T_102 (T_96 (show P_23 A from (inferInstance : IsLocalRing A))))
    (fun h => not_P_50_R_1 (P_50.ulift_iff.mp h))

end DartLean
