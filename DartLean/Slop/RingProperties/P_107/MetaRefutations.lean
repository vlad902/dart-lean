module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_100008.NakayamaCycleWitness
public import DartLean.Slop.Rings.R_217.Properties
public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.Rings.R_100114.Properties
public import DartLean.Slop.Rings.R_100214.Def
public import DartLean.Slop.Rings.R_100219.Def
public import DartLean.Slop.Localization.LocalizationULift
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Completion.AdicCompletionEngines
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_107`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- `PROP_000107` (simple-injective) is **not** preserved by corner rings `eRe` (`METAPROP_000007`, no
fullness): `A = 𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1` is quasi-Frobenius, hence has
`P_107` (`NakayamaCycle.P_107_left_nakA`), while its corner at the non-full idempotent
`e = e₁ + e₂` is `T₂(𝔽₂) = R_217` (`R_217_cornerOf_nakA`), which does not
(`not_P_107_left_R_217`). -/
@[dart_metaproperty]
theorem not_MP_7_P_107.{u} : ¬ MP_7.{u} P_107 :=
  R_217_cornerOf_nakA.not_MP_7 (P_107.ulift_iff.mpr NakayamaCycle.P_107_left_nakA)
    (fun h => not_P_107_left_R_217 (P_107.ulift_iff.mp h))

/-- `PROP_000107` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_107.{u} : ¬ MP_10.{u} P_107 :=
  R_100015.not_MP_10_of_R_25 (P_107.ulift_iff.mpr P_107_left_R_25)
    (fun h => R_100015.not_P_107_C (P_107.ulift_iff.mp h))

/-- **Matrix rings — REFUTED**, on Clark's uniserial ring `R_54 = T(ℤ_(2), ℤ(2^∞))`.  `R_54` is
dual on both sides, hence left simple-injective (`P_107_left_R_54`).  `M₂(R_54)` is left Kasch
(`MP_2_P_81`), so if it were left simple-injective it would be left dual (Nicholson–Yousif Lemma 6.13),
which it is not (`R_54.not_P_91_left_matrix_ulift`: dual on both sides would make it continuous,
`T_200`, but it is not even CS). -/
@[dart_metaproperty]
theorem not_MP_2_P_107.{u} : ¬ MP_2.{u} P_107 := fun h =>
  R_54.not_P_107_left_matrix_ulift
    (h (R := ULift.{u} R_54) 2 two_pos (P_107.ulift_iff.mpr P_107_left_R_54))

/-- `PROP_000107` (simple-injective) is **not** preserved by localization (`METAPROP_000009`):
`ℤ ⋉ ℤ²` has no simple ideals, so it is simple-injective vacuously
(`R_100214.LocSocleFree.P_107_left_SF`), while its localization at `ℤ ∖ 0`, i.e. `ℚ ⋉ ℚ²` (local,
`𝔪² = 0`, two-dimensional socle), is not (`R_100214.LocSocleFree.not_P_107_left_L`).
See `DartLean/Slop/Rings/R_100214/LocalizationSocleFree.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_107.{u} : ¬ MP_9.{u} P_107 :=
  R_100214.LocSocleFree.localizationOf.not_MP_9 (P_107.ulift_iff.mpr R_100214.LocSocleFree.P_107_left_SF)
    (fun h => R_100214.LocSocleFree.not_P_107_left_L (P_107.ulift_iff.mp h))

/-- **`MP_13` (adic completion) is FALSE for `P_107`**.  `K[ℚ≥0] ⋉ K[ℚ≥0]²` has no
simple ideals; its completion along the idempotent ideal `J ⋉ J²` is `K ⋉ K²` (two-dimensional
socle).  See `DartLean/Slop/Rings/R_100214/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_13_P_107.{u} : ¬ MP_13.{u} P_107 :=
  not_MP_13_of_surjective_ker_mul_self (R_100214.IdealizationIdem.Φ (ULift.{u} ℚ))
    (R_100214.IdealizationIdem.Φ_surjective _) R_100214.IdealizationIdem.ker_mul_self
    (R_100214.IdealizationIdem.P_107_R _) (R_100214.IdealizationIdem.not_P_107_L _)

/-- **`MP_11` (local property) is FALSE for `P_107`.**  DART-unrecorded.  Witness
`E = {(a, b) ∈ (ℕ → 𝔽₂) × ℤ/4 : aₙ ≡ b mod 2 for n ≫ 0}`
(`DartLean/Slop/Rings/R_100219/Def.lean`): every stalk is `𝔽₂` or a quotient of `ℤ/4`, hence
FI-injective, hence simple-injective (`T_159`); but `f (a, b) = (0, b)` on
`T = {x : x.2 ∈ {0, 2}}` has simple image `{0, (0, 2)}` and does not extend. -/
@[dart_metaproperty]
theorem not_MP_11_P_107.{u} : ¬ MP_11.{u} P_107 := fun h =>
  R_100219.not_P_107_left <| P_107.ulift_iff.{0, u}.mp <|
    h (R := ULift.{u} R_100219.E) fun 𝔭 _ =>
      P_107_transfer (locULiftEquiv 𝔭).symm (T_159 (R_100219.P_108_left_localization _))

end DartLean
