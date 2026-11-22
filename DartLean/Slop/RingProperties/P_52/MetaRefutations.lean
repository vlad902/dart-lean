module

public import DartLean.RingProperties.P_52.Def
public import DartLean.Slop.Rings.R_83.Properties
public import DartLean.Slop.Rings.R_100103.CenterIntExchange
public import DartLean.Slop.Rings.R_1.Properties
public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.Framework.LocalStalkEngines

@[expose] public section

/-! # Hand-written refutations for `P_52` (clean rings)

`not_MP_8_P_52`: DaRT records `has_metaproperty: false` for `MP_8` with no witness.  Šter's ring
`R_83` (J. Šter, *The clean property is not a Morita invariant*, J. Algebra 420 (2014), Thm 6.2)
is not clean (`not_P_52_R_83`, proved) but is the full corner at `E₀₀` of the clean ring
`Mₙ(R_83)` (`DartLean.Ster2014.P_52_matrix_R_83'`).
(Equivalently: `MP_2 P_52` holds, so `MP_8 P_52 → MP_1 P_52` by `MP_1_of_MP_2_and_MP_8`.) -/

namespace DartLean

/-- `PROP_000052` (clean) is not inherited by full corners (`METAPROP_000008`). -/
@[dart_metaproperty]
theorem not_MP_8_P_52.{u} : ¬ MP_8.{u} P_52 := by
  obtain ⟨prm⟩ := R_83.Param.nonempty.{u}
  have hn : 0 < prm.n := by have := prm.two_le; omega
  exact fun hP => not_P_52_R_83 prm
    ((MatrixPatterns.fullCornerOf (B := R_83 prm) hn).left_of_MP_8 hP (DartLean.Ster2014.P_52_matrix_R_83' prm))

/-- `PROP_000052` (clean) does not pass to the centre (`METAPROP_000010`). Witness:
`CenterTopRegular.RR` is clean (`R_100103.P_52_RR`), and its centre is `ℤ = R_1`
(`CenterTopRegular.centerEquiv`), which is not (`not_P_52_R_1`). -/
@[dart_metaproperty]
theorem not_MP_10_P_52.{u} : ¬ MP_10.{u} P_52 :=
  R_100103.not_MP_10_of_RR (P_52.ulift_iff.mpr R_100103.P_52_RR)
    (fun h => not_P_52_R_1 (P_52.ulift_iff.mp h))

open LocNonLocal in
/-- DaRT-unrecorded: `PROP_000052` does not satisfy `METAPROP_000009` (localization).
`R = k⟦x⟧⟦y⟧` is local, hence clean; in the domain `T = k⟦x⟧⟦y⟧[1/(x+y)]` (`LocNonLocal.NLWitness`)
a clean element is a unit or `1` plus a unit, which fails for `x/(x+y)`.
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_52.{u} : ¬ MP_9.{u} P_52 :=
  fun h => not_P_52_of_add_eq_one nlA_add_nlB not_isUnit_nlA not_isUnit_nlB
    (h (Submonoid.powers nlS) (P_52_base NLBase))

/-- **`MP_11` (locality) fails for `P_52`**, DART-unrecorded.  Every commutative local
ring has `P_52` (local ⟹ semiperfect ⟹ clean: `T_96`, `T_101`), so all stalks of `ℤ` (`ℤ_(p)`, `ℚ`) have it, but `ℤ = R_1` does not
(`not_P_52_R_1`).  Engine: `not_MP_11_of_forall_isLocalRing` (`LocalStalkEngines.lean`). -/
@[dart_metaproperty]
theorem not_MP_11_P_52.{u} : ¬ MP_11.{u} P_52 :=
  not_MP_11_of_forall_isLocalRing (B := ULift.{u} R_1)
    (fun A _ _ => T_101 (T_96 (show P_23 A from (inferInstance : IsLocalRing A))))
    (fun h => not_P_52_R_1 (P_52.ulift_iff.mp h))

end DartLean
