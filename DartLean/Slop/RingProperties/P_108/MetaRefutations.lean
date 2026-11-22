module

public import DartLean.Slop.Rings.R_100008.NakayamaCycleWitness
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_217.Properties
public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.Rings.R_100114.Properties
public import DartLean.Slop.Idealization.LocalizationMatlisIdealization
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Rings.R_122.Completion
public import DartLean.Slop.Rings.R_84.P_generated
public import DartLean.Slop.Rings.R_122.P_78
public import DartLean.Slop.Rings.R_100219.Def
public import DartLean.Slop.Localization.LocalizationULift
public import DartLean.Slop.RingProperties.P_108.Def
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written refutations of metaproperties for `P_108` -/

namespace DartLean

/-- `PROP_000108` (FI-injective) is **not** preserved by corner rings `eRe` (`METAPROP_000007`, no
fullness): `A = 𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1` is quasi-Frobenius, hence has
`P_108` (`NakayamaCycle.P_108_left_nakA`), while its corner at the non-full idempotent
`e = e₁ + e₂` is `T₂(𝔽₂) = R_217` (`R_217_cornerOf_nakA`), which does not
(`not_P_108_left_R_217`). -/
@[dart_metaproperty]
theorem not_MP_7_P_108.{u} : ¬ MP_7.{u} P_108 :=
  R_217_cornerOf_nakA.not_MP_7 (P_108.ulift_iff.mpr NakayamaCycle.P_108_left_nakA)
    (fun h => not_P_108_left_R_217 (P_108.ulift_iff.mp h))

/-- `PROP_000108` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_108.{u} : ¬ MP_10.{u} P_108 :=
  R_100015.not_MP_10_of_R_25 (P_108.ulift_iff.mpr P_108_left_R_25)
    (fun h => R_100015.not_P_108_C (P_108.ulift_iff.mp h))

/-- **Matrix rings — REFUTED**, on Clark's uniserial ring `R_54 = T(ℤ_(2), ℤ(2^∞))`.  `R_54` is
dual on both sides, hence left F-injective (`P_108_left_R_54`).  `M₂(R_54)` is left Kasch
(`MP_2_P_81`), so if it were left F-injective it would be left dual (Nicholson–Yousif Lemma 6.13),
which it is not (`R_54.not_P_91_left_matrix_ulift`: dual on both sides would make it continuous,
`T_200`, but it is not even CS). -/
@[dart_metaproperty]
theorem not_MP_2_P_108.{u} : ¬ MP_2.{u} P_108 := fun h =>
  R_54.not_P_108_left_matrix_ulift
    (h (R := ULift.{u} R_54) 2 two_pos (P_108.ulift_iff.mpr P_108_left_R_54))

/-- `PROP_000108` does not pass to localizations (`METAPROP_000009`). DART-unrecorded.
Witness: the Nagata idealization `R = ℚ⟦x⟧⟦y⟧ ⋉ E(ℚ)` of the injective hull of the residue field
(`DartLean/Slop/Idealization/LocalizationMatlisIdealization.lean`) is self-injective with a minimum nonzero
ideal, hence pseudo-Frobenius, while `R[1/(x, 0)] ≅ ℚ⟦x⟧⟦y⟧[1/x]` is a domain that is not a
field. -/
@[dart_metaproperty]
theorem not_MP_9_P_108.{u} : ¬ MP_9.{u} P_108 :=
  (LocMatlis.localizationOf (K := ℚ)).not_MP_9 (P_108.ulift_iff.mpr LocMatlis.P_108_MR)
    (fun h => LocMatlis.not_P_108_TL (P_108.ulift_iff.mp h))

/-! ## Power series rings (`MP_14`) — **REFUTED**

**DART-unrecorded** (`METAPROP_000014` has no record for `PROP_000108`).

**Witness**: `F2Witness = ULift (ZMod 2)`, a field, hence semisimple, hence self-injective, hence
FI-injective (`P_108_left_of_injective`).  `R⟦X⟧` is FI-injective for **no** nontrivial ring `R`.

**Reason**: FI-injectivity implies principal injectivity (`DartLean.T_160`,
`DartLean/Slop/PowerSeries/PowerSeriesInjective.lean`) — a homomorphism out of a *principal* left ideal `Ra`
always has principal, hence finitely generated, range `R · f(a)`
(`range_eq_span_singleton_of_span_singleton`) — and `R⟦X⟧` is never principally injective
(`not_P_95_powerSeries`; see `P_95/MetaRefutations.lean`, Nicholson-Yousif Lemma 5.1).  Concretely the
"divide by `X`" map `R⟦X⟧ · X → R⟦X⟧`, `g * X ↦ g`, has range `⊤` (certainly finitely generated)
and does not extend, since an extension would invert `X`. -/

/-- **`MP_11` (local property) is FALSE for `P_108`.**  DART-unrecorded.  Witness
`E = {(a, b) ∈ (ℕ → 𝔽₂) × ℤ/4 : aₙ ≡ b mod 2 for n ≫ 0}`
(`DartLean/Slop/Rings/R_100219/Def.lean`): every stalk is `𝔽₂` or a quotient of `ℤ/4`, hence
FI-injective; but `E` is not even simple-injective (`T_159`): `f (a, b) = (0, b)` on
`T = {x : x.2 ∈ {0, 2}}` has simple image `{0, (0, 2)}` and does not extend. -/
@[dart_metaproperty]
theorem not_MP_11_P_108.{u} : ¬ MP_11.{u} P_108 := fun h =>
  R_100219.not_P_107_left <| T_159 <| P_108.ulift_iff.{0, u}.mp <|
    h (R := ULift.{u} R_100219.E) fun 𝔭 _ =>
      P_108_transfer (locULiftEquiv 𝔭).symm (R_100219.P_108_left_localization _)

end DartLean
