module

public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.Rings.R_100103.CenterIntExchange
public import DartLean.Slop.Rings.R_1.Properties
public import DartLean.Slop.Rings.R_61.LocalizationAwayX
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Framework.LocalStalkEngines
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # Hand-written refutations for `P_27` (stable range 1) -/

namespace DartLean

/-- `PROP_000027` (stable range 1) does not pass to the centre (`METAPROP_000010`). Witness:
`CenterTopRegular.RR` has `P_27` (`R_100103.P_27_RR`), and its centre is `ℤ = R_1`
(`CenterTopRegular.centerEquiv`), which does not (`not_P_27_R_1`). -/
@[dart_metaproperty]
theorem not_MP_10_P_27.{u} : ¬ MP_10.{u} P_27 :=
  R_100103.not_MP_10_of_RR (P_27.ulift_iff.mpr R_100103.P_27_RR)
    (fun h => not_P_27_R_1 (P_27.ulift_iff.mp h))

/-- DaRT-unrecorded: `PROP_000027` does not satisfy `METAPROP_000009` (localization).
`R_61 = ℚ[X, Y]_{(X, Y)}` is local, so it has `P_27`; its localization `T = R_61[1/x]`
(`LocR61.T61`) does not: `y + z · (x - y²)/x` is never a unit — writing it as `w / x^{m+1}`, `w ≡ y x^{m+1}
(mod x - y²)`, a unit would force `w ~ xⁱ` (`x` prime), and `X ↦ t², Y ↦ t` gives `t`-orders
`2m+3 = 2i`.
Engine: `DartLean/Slop/Rings/R_61/LocalizationAwayX.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_27.{u} : ¬ MP_9.{u} P_27 :=
  LocR61.localizationOf.not_MP_9 (P_27.ulift_iff.mpr P_27_R_61)
    (fun h => LocR61.not_P_27_T61 (P_27.ulift_iff.mp h))

/-! ### `MP_11` (locality) is **FALSE** for `P_27` -/

/-- **`MP_11` is FALSE for `P_27` (stable range 1).**  DART-unrecorded.  Local rings have stable
range 1 (`isStableRange1_of_isLocalRing`), so every stalk of `ℤ` does; `ℤ` does not
(`not_P_27_R_1`).  See `not_MP_11_of_forall_isLocalRing`. -/
@[dart_metaproperty]
theorem not_MP_11_P_27.{u} : ¬ MP_11.{u} P_27 :=
  not_MP_11_of_forall_isLocalRing (B := ULift.{u} R_1)
    (fun _ _ _ => isStableRange1_of_isLocalRing)
    (fun h => not_P_27_R_1 (P_27.ulift_iff.mp h))

end DartLean
