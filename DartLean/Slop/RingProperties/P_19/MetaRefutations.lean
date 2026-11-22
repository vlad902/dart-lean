module

public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_217.Properties
public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.RingProperties.P_19.Meta
public import DartLean.Slop.RingTheorems.T_25
public import DartLean.Slop.NCAdicCompletion.QuasiFrobenius
public import DartLean.Slop.NCAdicCompletion.Triangular
public import Mathlib.Combinatorics.Matroid.Init

@[expose] public section

/-! # Hand-written refutations of metaproperties for `P_19` -/

namespace DartLean

/-- `PROP_000019` (quasi-Frobenius) is **not** preserved by corner rings `eRe` (`METAPROP_000007`, no
fullness): `A = 𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1` is quasi-Frobenius, hence has
`P_19` (`NakayamaCycle.P_19_nakA`), while its corner at the non-full idempotent
`e = e₁ + e₂` is `T₂(𝔽₂) = R_217` (`R_217_cornerOf_nakA`), which does not
(`not_P_19_R_217`). -/
@[dart_metaproperty]
theorem not_MP_7_P_19.{u} : ¬ MP_7.{u} P_19 :=
  R_217_cornerOf_nakA.not_MP_7 (P_19.ulift_iff.mpr NakayamaCycle.P_19_nakA)
    (fun h => not_P_19_R_217 (P_19.ulift_iff.mp h))

/-- `PROP_000019` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_19.{u} : ¬ MP_10.{u} P_19 :=
  R_100015.not_MP_10_of_R_25 (P_19.ulift_iff.mpr P_19_R_25)
    (fun h => R_100015.not_P_19_C (P_19.ulift_iff.mp h))

/-- **`MP_6` is FALSE for `P_19`.**  Only the Noetherian conjunct fails; see `MP_6_P_80`. -/
@[dart_metaproperty]
theorem not_MP_6_P_19 : ¬ MP_6.{u} P_19 :=
  not_MP_6_of_booleanWitness (P := P_19) P_19_f2Witness not_P_19_booleanWitness

/-! ## Power series rings (`MP_14`) — **REFUTED**

**DART-unrecorded** (`METAPROP_000014` has no record for `PROP_000019`).

**Witness**: `F2Witness = ULift (ZMod 2)`, a field, hence quasi-Frobenius (`P_19_f2Witness`).
`F2Witness⟦X⟧` is not quasi-Frobenius, and neither is `R⟦X⟧` for **any** nontrivial `R`.

**Reason**: `P_19 = P_64.left ∧ P_80.left` (Noetherian + self-injective).  The *Noetherian*
conjunct survives — `R⟦X⟧` is Noetherian whenever `R` is (Hilbert basis for power series) — but
the *self-injective* conjunct never does: `not_injective_powerSeries`
(`DartLean/Slop/PowerSeries/PowerSeriesInjective.lean`), since `X` is a non-unit non-zero-divisor and a left
self-injective ring satisfies `r(l a) = aR` (Nicholson-Yousif, *Quasi-Frobenius Rings*, Cambridge
Tracts 158 (2003), Lemma 5.1, p. 96).  Equivalently and more classically: a QF ring is left
Artinian (Faith + Hopkins-Levitzki, `P19.isArtinianRing_of_isSemiprimaryRing` in `P_19/Def.lean`),
while `R⟦X⟧` is never Artinian for nontrivial `R` (`¬ MP_14 P_63`: the chain
`(X) ⊋ (X²) ⊋ ⋯` never stabilizes).

DART records `MP_12` false for `PROP_000019` as well; both columns fail through the same
self-injectivity conjunct. -/

/-! ### `MP_11` (locality) is **FALSE** for `P_19` -/

/-- **`MP_11` is FALSE for `P_19` (quasi-Frobenius).**  DART-unrecorded.  Every stalk of
`BooleanWitness = ∏ 𝔽₂` is a field, hence semisimple, hence QF (`T_25`); but QF rings are
Noetherian and `BooleanWitness` is not. -/
@[dart_metaproperty]
theorem not_MP_11_P_19.{u} : ¬ MP_11.{u} P_19 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_
    (fun h => not_isNoetherianRing_booleanWitness h.1)
  intro K _ hK
  let _ : Field K := hK.toField
  exact (T_25 (inferInstance : IsSemisimpleRing K)).1

/-- **`I`-adic completions — REFUTED** (noncommutative `MP_13`). The QF algebra
`A = 𝔽₂Q/rad²` (cyclic quiver on three vertices) has the idempotent ideal `A e₃ A`, so its
completion at it is `A ⧸ A e₃ A ≅ T₂(𝔽₂) = R_217` (`NakayamaCycle.proj`), which is not QF. -/
@[dart_metaproperty]
theorem not_MP_13_P_19.{u} : ¬ MP_13.{u} P_19 :=
  not_MP_13_of_surjective_of_forall_mem_ker_peirce.{u, 0} (R := NakA) (A := R_217)
    NakayamaCycle.proj NakayamaCycle.proj_surjective NakayamaCycle.peirce_ker
    (P_19.ulift_iff.mpr NakayamaCycle.P_19_nakA) (fun h => not_P_19_R_217 (P_19.ulift_iff.mp h))

end DartLean
