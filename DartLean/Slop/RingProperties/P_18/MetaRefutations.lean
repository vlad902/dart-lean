module

public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.RingTheorems.T_25
public import DartLean.Slop.NCAdicCompletion.QuasiFrobenius
public import DartLean.Slop.RingProperties.P_18.Def
public import DartLean.Slop.NCAdicCompletion.Triangular
public import DartLean.Slop.RingProperties.P_18.CommutativeQF
public import DartLean.Slop.RingProperties.P_19.Meta
public import DartLean.Slop.Rings.R_217.Properties
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written refutations for `P_18` -/

namespace DartLean

/-- `PROP_000018` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_18.{u} : ¬ MP_10.{u} P_18 :=
  R_100015.not_MP_10_of_R_25 (P_18.ulift_iff.mpr P_18_R_25)
    (fun h => R_100015.not_P_18_C (P_18.ulift_iff.mp h))

/-- `𝔽₂` is Frobenius: it is quasi-Frobenius and commutative, so
`P18.P_18_of_P_19_of_commRing` applies. -/
theorem P_18_f2Witness : P_18 F2Witness.{u} :=
  P18.P_18_of_P_19_of_commRing P_19_f2Witness

/-- **`MP_6` is FALSE for `P_18`** — DART already records `METAPROP_000006` false for
`PROP_000018`; this is the Lean confirmation, and it locates the failure precisely in the
Noetherian half of the quasi-Frobenius conjunct. -/
@[dart_metaproperty]
theorem not_MP_6_P_18 : ¬ MP_6.{u} P_18 :=
  not_MP_6_of_booleanWitness (P := P_18) P_18_f2Witness fun h => not_P_19_booleanWitness h.1

/-! ## Power series rings (`MP_14`) — **REFUTED**

**DART-unrecorded** (`METAPROP_000014` has no record for `PROP_000018`).

**Witness**: `F2Witness = ULift (ZMod 2)`, a field, hence Frobenius (`P_18_f2Witness`).

**Reason**: `P_18 = P_19 ∧ (soc R ≅ R ⧸ J(R))`, and the quasi-Frobenius conjunct already fails for
`R⟦X⟧` (see `¬ MP_14 P_19`): its own self-injectivity clause is refuted by
`not_injective_powerSeries` (`DartLean/Slop/PowerSeries/PowerSeriesInjective.lean`), because `X` is a non-unit
non-zero-divisor.  The socle clause fails independently and even more brutally:
`socle R⟦X⟧ = ⊥` for *every* ring `R` (`socle_powerSeries_eq_bot`,
`DartLean/Slop/Polynomial/PolynomialPowerSeriesSocle.lean`), while `R⟦X⟧ ⧸ J(R⟦X⟧) ≅ R ⧸ J(R)` is nonzero.
Classically: a Frobenius ring is Artinian, and `R⟦X⟧` never is.

DART records `MP_12` false for `PROP_000018`; the power-series column fails for the same two
reasons. -/

/-! ### `MP_11` (locality) is **FALSE** for `P_18` -/

/-- **`MP_11` is FALSE for `P_18` (Frobenius).**  DART-unrecorded.  Every stalk of
`BooleanWitness = ∏ 𝔽₂` is a field, hence semisimple, hence Frobenius (`T_25`); but Frobenius
rings are Noetherian and `BooleanWitness` is not. -/
@[dart_metaproperty]
theorem not_MP_11_P_18.{u} : ¬ MP_11.{u} P_18 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_
    (fun h => not_isNoetherianRing_booleanWitness h.1.1)
  intro K _ hK
  let _ : Field K := hK.toField
  exact T_25 (inferInstance : IsSemisimpleRing K)

/-- **`I`-adic completions — REFUTED** (noncommutative `MP_13`). The Frobenius algebra
`A = 𝔽₂Q/rad²` (cyclic quiver on three vertices, `NakayamaCycle.P_18_nakA`) has the idempotent
ideal `A e₃ A`, so its completion at it is `A ⧸ A e₃ A ≅ T₂(𝔽₂) = R_217`, which is not even QF. -/
@[dart_metaproperty]
theorem not_MP_13_P_18.{u} : ¬ MP_13.{u} P_18 :=
  not_MP_13_of_surjective_of_forall_mem_ker_peirce.{u, 0} (R := NakA) (A := R_217)
    NakayamaCycle.proj NakayamaCycle.proj_surjective NakayamaCycle.peirce_ker
    (P_18.ulift_iff.mpr NakayamaCycle.P_18_nakA)
    (fun h => not_P_19_R_217 (P_18.ulift_iff.mp h).1)

end DartLean
