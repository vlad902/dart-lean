module

public import DartLean.Slop.RingProperties.P_53.Def
public import DartLean.Slop.Rings.R_100103.CenterIntExchange
public import DartLean.Slop.Rings.R_1.Properties
public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.Framework.LocalStalkEngines

@[expose] public section

/-! # Hand-written refutations for `P_53` (Šter's weakly clean) -/

namespace DartLean

/-- `PROP_000053` (Šter's weakly clean) does not pass to the centre (`METAPROP_000010`). Witness:
`CenterTopRegular.RR` has `P_53` (`R_100103.P_53_RR`), and its centre is `ℤ = R_1`
(`CenterTopRegular.centerEquiv`), which does not (`not_P_53_R_1`). -/
@[dart_metaproperty]
theorem not_MP_10_P_53.{u} : ¬ MP_10.{u} P_53 :=
  R_100103.not_MP_10_of_RR (P_53.ulift_iff.mpr R_100103.P_53_RR)
    (fun h => not_P_53_R_1 (P_53.ulift_iff.mp h))

open LocNonLocal in
/-- DaRT-unrecorded: `PROP_000053` does not satisfy `METAPROP_000009` (localization).
`R = k⟦x⟧⟦y⟧` is local, hence clean, hence weakly clean (`T_133`); in the domain `T =
k⟦x⟧⟦y⟧[1/(x+y)]` (`LocNonLocal.NLWitness`) the idempotent in a weakly-clean decomposition of `a =
x/(x+y)` is `0` or `1`, forcing `a` or `a - 1 = -y/(x+y)` to be a unit, neither of which is.
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_53.{u} : ¬ MP_9.{u} P_53 :=
  fun h => not_P_53_of_add_eq_one nlA_add_nlB not_isUnit_nlA not_isUnit_nlB
    (h (Submonoid.powers nlS) (P_53_base NLBase))

/-- **`MP_11` (locality) fails for `P_53`**, DART-unrecorded.  Every commutative local
ring has `P_53` (local ⟹ clean ⟹ weakly clean: `T_96`, `T_101`, `T_133`), so all stalks of `ℤ` (`ℤ_(p)`, `ℚ`) have it, but `ℤ = R_1` does not
(`not_P_53_R_1`).  Engine: `not_MP_11_of_forall_isLocalRing` (`LocalStalkEngines.lean`). -/
@[dart_metaproperty]
theorem not_MP_11_P_53.{u} : ¬ MP_11.{u} P_53 :=
  not_MP_11_of_forall_isLocalRing (B := ULift.{u} R_1)
    (fun A _ _ => T_133 (T_101 (T_96 (show P_23 A from (inferInstance : IsLocalRing A)))))
    (fun h => not_P_53_R_1 (P_53.ulift_iff.mp h))

end DartLean
