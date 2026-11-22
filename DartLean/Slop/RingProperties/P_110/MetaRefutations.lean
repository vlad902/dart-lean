module

public import DartLean.Slop.Rings.R_16.Properties
public import DartLean.Slop.Rings.R_23.Properties
public import DartLean.Slop.Rings.R_100200.QuadrantCrossWitness
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.Localization.LocalizationBooleanFin
public import DartLean.Slop.RingProperties.P_110.UTPolyNotCS
public import DartLean.Slop.Rings.R_52.EvConstBooleanWitness
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.RingProperties.P_106.Meta

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_110`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- `PROP_000110` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_110.{u} : ¬ MP_10.{u} P_110 :=
  R_100015.not_MP_10_of_R_25 (P_110.ulift_iff.mpr P_110_left_R_25)
    (fun h => R_100015.not_P_110_C (P_110.ulift_iff.mp h))

/-- DaRT-unrecorded: `PROP_000110` does not satisfy `METAPROP_000009` (localization).
`B = ∏_{ℕ×ℕ} 𝔽₂` is CS (self-injective); its localization at the indicators of cofinite sets is
`P(ℕ×ℕ)/fin`, which is not CS (a non-complete Boolean algebra).
Engine: `DartLean/Slop/Localization/LocalizationBooleanFin.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_110.{u} : ¬ MP_9.{u} P_110 :=
  fun h => LocBoolFin.not_isCSRing_T (isCSRing_of_P_110
    (h LocBoolFin.S (P_110_of_isCSRing (isCSRing_of_injective LocBoolFin.P_80_B))))

/-- DaRT-unrecorded: `PROP_000110` (CS) does not satisfy `METAPROP_000007` (corners, no
fullness).  The twisted trivial extension `Λ = [[B, DB], [DB, B]]` of `B = 𝔽₂[u, v]/(u, v)²` is
a Frobenius algebra, hence left self-injective, hence left CS; its corner at `e₁` is
`B = R_23`, local and not uniform, hence not CS (`not_P_110_left_R_23`).
Engine: `DartLean/Slop/Rings/R_100155/TwistedTrivialExtensionWitness.lean`. -/
@[dart_metaproperty]
theorem not_MP_7_P_110.{u} : ¬ MP_7.{u} P_110 :=
  R_23_cornerOf_twistedTrivExt.not_MP_7 (P_110.ulift_iff.mpr R_100155.P_110_left_L)
    (fun h => not_P_110_left_R_23 (P_110.ulift_iff.mp h))

/-! ## `MP_2` (matrix rings) and `MP_1` (Morita) — **REFUTED** -/

/-! ## `MP_12` (polynomial rings) and `MP_14` (power series) — **REFUTED**

DART-unrecorded.  Witness `T₂(𝔽₂) = R_16 ⟨2⟩`, left CS (`P_110_left_R_16`), while in
`T₂(𝔽₂)[X]` and `T₂(𝔽₂)⟦X⟧` the left annihilator of `!![0, 1; 0, X]` is not essential in any
summand (`DartLean/Slop/RingProperties/P_110/UTPolyNotCS.lean`; Dung–Huynh–Smith–Wisbauer, *Extending Modules*). -/

@[dart_metaproperty]
theorem not_MP_14_P_110.{u} : ¬ MP_14.{u} P_110 :=
  (show PowerSeriesOf (PowerSeries (R_16 ⟨2, by norm_num⟩)) (R_16 ⟨2, by norm_num⟩) from
      ⟨RingEquiv.refl _⟩).not_MP_14
    (P_110.ulift_iff.mpr (P_110_left_R_16 _))
    (fun h => UTNotCS.not_P_110_left_powerSeries_UT (ZMod 2) (P_110.ulift_iff.mp h))

section

universe u

/-- A field is CS: every ideal is `⊥` or `⊤`, hence a direct summand, essential in itself. -/
theorem isCSRing_of_isField {K : Type u} [CommRing K] (hK : IsField K) : IsCSRing K := by
  let := hK.toField
  refine fun N => ⟨N, ?_, le_rfl, fun L hL hL0 => by rwa [inf_eq_right.mpr hL]⟩
  rcases Ideal.eq_bot_or_top N with rfl | rfl
  · exact ⟨⊤, isCompl_bot_top⟩
  · exact ⟨⊥, isCompl_top_bot⟩

/-- **`MP_11` ("is local") is FALSE for `P_110`.**  DART-unrecorded.  `EvConstBW` (eventually-constant
`𝔽₂`-sequences, DART's `R_52`) is Boolean, so every stalk is a field, hence CS; but the ideal
`oddZero` of sequences vanishing at the odd places is essential in no direct summand
(`EvConstBW.not_P_110`): a summand `eR ⊇ oddZero` has `e` equal to `1` at every even place, hence
eventually `1`, hence at some odd place, where it splits off a summand missing `oddZero`. -/
@[dart_metaproperty]
theorem not_MP_11_P_110 : ¬ MP_11.{u} P_110 :=
  not_MP_11_of_boolean_witness EvConstBW.boolean
    (fun hK => P_110_of_isCSRing (isCSRing_of_isField hK)) EvConstBW.not_P_110

end

/-- **`MP_13` (`I`-adic completion) is FALSE for `P_110`.**  DART-unrecorded.  The domain
`R = ℚ[ℚ≥0 × ℚ≥0]` is IN, hence quasi-continuous and CS (`P_106_of_isDomain`, `T_158`, `T_157`); the
ideal `I` of open-quadrant monomials is idempotent, so the `I`-adic completion is `R ⧸ I`, the
coordinate cross `ℚ[x^ℚ≥0] ×_ℚ ℚ[y^ℚ≥0]`, which is not CS (`(x̄) ⊓ (ȳ) = 0`, no idempotent
separates them).  See `DartLean/Slop/Rings/R_100200/QuadrantCrossWitness.lean`. -/
@[dart_metaproperty]
theorem not_MP_13_P_110.{u} : ¬ MP_13.{u} P_110 :=
  not_MP_13_of_idempotent_ideal (R_100200.I (ULift.{u} ℚ)) (R_100200.I_ne_top _)
    (R_100200.I_mul_self _) (T_157 (T_158 (P_106_of_isDomain _)))
    (R_100200.not_P_110_S _)

end DartLean
