module

public import DartLean.Slop.Rings.R_96.Properties
public import DartLean.Slop.RingProperties.P_146.Def
public import DartLean.Slop.Rings.R_100078.Def
public import DartLean.Slop.Products.EvConstCompletion
public import DartLean.Slop.Rings.R_100103.CenterIntExchange
public import DartLean.Slop.Rings.R_1.Properties
public import DartLean.Slop.Rings.R_61.LocalizationAwayX
public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Framework.RingRelationMeta

@[expose] public section

/-! # Hand-written refutations for `P_146` (potent) -/

namespace DartLean

/-- `PROP_000146` (potent) does not pass to the centre (`METAPROP_000010`). Witness:
`CenterTopRegular.RR` has `P_146` (`R_100103.P_146_RR`), and its centre is `ℤ = R_1`
(`CenterTopRegular.centerEquiv`), which does not (`not_P_146_R_1`). -/
@[dart_metaproperty]
theorem not_MP_10_P_146.{u} : ¬ MP_10.{u} P_146 :=
  R_100103.not_MP_10_of_RR (P_146.ulift_iff.mpr R_100103.P_146_RR)
    (fun h => not_P_146_R_1 (P_146.ulift_iff.mp h))

/-- **`MP_11` ("is local") is FALSE for `P_146` (potent).**  DART-unrecorded.  Every commutative
local ring is potent (local ⟹ exchange, `T_380`, ⟹ potent, `T_378`), so every stalk of `ℤ` is
potent, while `ℤ` is not (`not_P_146_R_1`: no nonzero idempotent in `(2)`). -/
@[dart_metaproperty]
theorem not_MP_11_P_146.{u} : ¬ MP_11.{u} P_146 := fun h =>
  not_P_146_R_1 (P_146.ulift_iff.mp (h (R := ULift.{u} R_1) fun 𝔭 _ =>
    T_378 ((T_380 (R := Localization.AtPrime 𝔭)).mpr
      (inferInstance : IsLocalRing (Localization.AtPrime 𝔭))).1))

/-- **`MP_2` (matrix rings) is FALSE for `P_146` (potent).**  DART-unrecorded.
`W = R_100078 = R(S_{J(S)}, S)` with `S = R_186` is potent, but `M₂(W)` is not lift/rad
(Diesl–Dittmer–Nielsen, *Idempotent lifting and ring extensions*, J. Algebra Appl. **15** (2016)
1650112, Thm. 2.1, transported along the eventual-value map). -/
@[dart_metaproperty]
theorem not_MP_2_P_146.{u} : ¬ MP_2.{u} P_146 :=
  MatrixRingOf.not_MP_2 (MatrixPatterns.matrixRingOf (B := R_100078) two_pos)
    (P_146.ulift_iff.mpr R_100078.P_146_W)
    (fun h => R_100078.not_liftRad_M2W (P_146.ulift_iff.mp h).2)

end DartLean
