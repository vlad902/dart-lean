module

public import DartLean.Slop.RingProperties.P_47.Def
public import DartLean.Slop.Rings.R_100103.CenterIntExchange
public import DartLean.Slop.Rings.R_1.Properties
public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.Framework.LocalStalkEngines

@[expose] public section

/-! # Hand-written refutations for `P_47` (exchange) -/

namespace DartLean

/-- `PROP_000047` (exchange) does not pass to the centre (`METAPROP_000010`). Witness:
`CenterTopRegular.RR` has `P_47` (`R_100103.P_47_RR`), and its centre is `ℤ = R_1`
(`CenterTopRegular.centerEquiv`), which does not (`not_P_47_R_1`). -/
@[dart_metaproperty]
theorem not_MP_10_P_47.{u} : ¬ MP_10.{u} P_47 :=
  R_100103.not_MP_10_of_RR (P_47.ulift_iff.mpr R_100103.P_47_RR)
    (fun h => not_P_47_R_1 (P_47.ulift_iff.mp h))

open LocNonLocal in
/-- DaRT-unrecorded: `PROP_000047` does not satisfy `METAPROP_000009` (localization).
`R = k⟦x⟧⟦y⟧` is local, hence exchange; `T = k⟦x⟧⟦y⟧[1/(x+y)]` (`LocNonLocal.NLWitness`) is a domain
(only idempotents `0`, `1`) with `x/s + y/s = 1` and neither summand a unit, so the exchange
property fails at that pair.
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_47.{u} : ¬ MP_9.{u} P_47 :=
  fun h => not_P_47_of_add_eq_one nlA_add_nlB not_isUnit_nlA not_isUnit_nlB
    (h (Submonoid.powers nlS) (P_47_base NLBase))

/-- **`MP_11` (locality) fails for `P_47`**, DART-unrecorded.  Every commutative local
ring has `P_47` (`T_380`), so all stalks of `ℤ` (`ℤ_(p)`, `ℚ`) have it, but `ℤ = R_1` does not
(`not_P_47_R_1`).  Engine: `not_MP_11_of_forall_isLocalRing` (`LocalStalkEngines.lean`). -/
@[dart_metaproperty]
theorem not_MP_11_P_47.{u} : ¬ MP_11.{u} P_47 :=
  not_MP_11_of_forall_isLocalRing (B := ULift.{u} R_1)
    (fun A _ _ => (T_380.mpr (show P_23 A from (inferInstance : IsLocalRing A))).1)
    (fun h => not_P_47_R_1 (P_47.ulift_iff.mp h))

end DartLean
