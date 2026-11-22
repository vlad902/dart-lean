module

public import DartLean.Slop.Rings.R_100008.NakayamaCycleWitness
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_217.Properties
public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.Localization.LocalizationBooleanFin
public import DartLean.Slop.Rings.R_52.EvConstBooleanWitness
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Rings.R_122.Completion
public import DartLean.Slop.Rings.R_84.P_generated
public import DartLean.Slop.Rings.R_122.P_78
public import DartLean.RingProperties.P_80.Def
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written refutations of metaproperties for `P_80` -/

namespace DartLean

/-- `PROP_000080` (self-injective) is **not** preserved by corner rings `eRe` (`METAPROP_000007`, no
fullness): `A = 𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1` is quasi-Frobenius, hence has
`P_80` (`NakayamaCycle.P_80_left_nakA`), while its corner at the non-full idempotent
`e = e₁ + e₂` is `T₂(𝔽₂) = R_217` (`R_217_cornerOf_nakA`), which does not
(`not_P_80_left_R_217`). -/
@[dart_metaproperty]
theorem not_MP_7_P_80.{u} : ¬ MP_7.{u} P_80 :=
  R_217_cornerOf_nakA.not_MP_7 (P_80.ulift_iff.mpr NakayamaCycle.P_80_left_nakA)
    (fun h => not_P_80_left_R_217 (P_80.ulift_iff.mp h))

/-- `PROP_000080` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_80.{u} : ¬ MP_10.{u} P_80 :=
  R_100015.not_MP_10_of_R_25 (P_80.ulift_iff.mpr P_80_left_R_25)
    (fun h => R_100015.not_P_80_C (P_80.ulift_iff.mp h))

/-- DaRT-unrecorded: `PROP_000080` does not satisfy `METAPROP_000009` (localization).
`B = ∏_{ℕ×ℕ} 𝔽₂` is self-injective (a product of fields); its localization at the indicators of cofinite sets is
`P(ℕ×ℕ)/fin`, which is not CS (a non-complete Boolean algebra).
Engine: `DartLean/Slop/Localization/LocalizationBooleanFin.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_80.{u} : ¬ MP_9.{u} P_80 :=
  fun h => LocBoolFin.not_isCSRing_T
    (isCSRing_of_injective (h LocBoolFin.S LocBoolFin.P_80_B))

/-! ## Power series rings (`MP_14`) — **REFUTED**

**DART-unrecorded** (`METAPROP_000014` has no record for `PROP_000080`).

**Witness**: `F2Witness = ULift (ZMod 2)`, a field, hence semisimple, hence left self-injective
(`Module.injective_of_isSemisimpleRing`).  `F2Witness⟦X⟧` is not left self-injective — and neither
is `R⟦X⟧` for **any** nontrivial ring `R`.

**Reason** (`not_injective_powerSeries`, `DartLean/Slop/PowerSeries/PowerSeriesInjective.lean`): right
multiplication by `X` is injective on `R⟦X⟧`, so `l(X) = 0` and therefore `r(l(X)) = R⟦X⟧`, while
`X · R⟦X⟧ = (X)` is proper.  A left self-injective ring satisfies `r(l(a)) = aR` for every `a`
(Nicholson–Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts 158 (2003), Lemma 5.1, p. 96 —
formalized here as `P_95_iff` / `pInjective_of_injective`), so `R⟦X⟧` fails even the much weaker
principal injectivity.  Classically: a left self-injective ring is Dedekind finite and its
non-zero-divisors are units, but `X` is a non-unit non-zero-divisor.

DART records `MP_12` false for `PROP_000080` by the same phenomenon on `R[X]`. -/

section

universe u

/-- **`MP_11` ("is local") is FALSE for `P_80`.**  DART-unrecorded.  `EvConstBW` (eventually-constant
`𝔽₂`-sequences, DART's `R_52`) is Boolean, so every stalk is a field, hence self-injective; but it
is not self-injective (`EvConstBW.not_P_80`: `x ↦ x · χ_even` on the eventually-zero ideal does not
extend).  `∏_ℕ 𝔽₂` would not do: it *is* self-injective. -/
@[dart_metaproperty]
theorem not_MP_11_P_80 : ¬ MP_11.{u} P_80 :=
  not_MP_11_of_boolean_witness EvConstBW.boolean
    (fun {K} _ hK => by let := hK.toField; exact Module.injective_of_isSemisimpleRing K K)
    EvConstBW.not_P_80

end

end DartLean
