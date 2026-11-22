module

public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.Rings.R_100173.Def
public import DartLean.Slop.Rings.R_100086.Def
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Products.PiCentralIdempotent
public import DartLean.Slop.Framework.LocalMetaProperty
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written refutations for `P_105` -/

namespace DartLean

/-- `PROP_000105` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_105.{u} : ¬ MP_10.{u} P_105 :=
  R_100015.not_MP_10_of_R_25 (P_105.ulift_iff.mpr P_105_left_R_25)
    (fun h => R_100015.not_P_105_C (P_105.ulift_iff.mp h))

/-- `PROP_000105` (uniform) is **not** preserved by localization (`METAPROP_000009`):
`R = A ⋉ M` with `A = ℤ ×_{𝔽₂} ℤ` and `M` the two Prüfer `2`-groups amalgamated along their
socles is uniform (every nonzero ideal contains `(0, m₀)`, `R_100173.P_105_left_R`),
but inverting `σ = ((2, 2), 0)` makes `(2, 0)` and `(0, 2)` nonzero orthogonal elements summing
to a unit, so `R[1/σ]` is not uniform (`R_100173.not_P_105_left_T`).  See
`DartLean/Slop/Rings/R_100173/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_105.{u} : ¬ MP_9.{u} P_105 :=
  haveI : Nontrivial R_100173.T := ⟨⟨_, 0, R_100173.ne_zero_a₁⟩⟩
  R_100173.localizationOf.not_MP_9 (P_105.ulift_iff.mpr R_100173.P_105_left_R)
    (fun h => R_100173.not_P_105_left_T (P_105.ulift_iff.mp h))

section

universe u

theorem P_105_qWitness : P_105.left QWitness.{u} := by
  refine ⟨inferInstance, fun I J hI hJ => ?_⟩
  rw [(IsSimpleOrder.eq_bot_or_eq_top I).resolve_left hI,
    (IsSimpleOrder.eq_bot_or_eq_top J).resolve_left hJ, inf_idem]
  exact top_ne_bot

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000105`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `P_105`'s predicate carries `Nontrivial R` explicitly, so the zero
ring fails `P_105` and `MP_7 P_105` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_105 : ¬ MP_7 P_105 :=
  not_MP_7_of_requires_nontrivial (P := P_105)
    (fun h => h.1) P_105_qWitness

/-! ### `MP_11` (locality) is **FALSE** for `P_105` -/

/-- **Being a uniform ring is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000105`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  A field is uniform (its only nonzero ideal
is `⊤`), but in `BooleanWitness` the nonzero principal ideals `(e₀)` and `(e₁)` meet in `⊥`
(`booleanWitnessIdem_span_inf_eq_bot`).

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_105 : ¬ MP_11 P_105 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    let _ : Field K := hK.toField
    refine ⟨inferInstance, fun I J hI hJ => ?_⟩
    rcases I.eq_bot_or_top with rfl | rfl
    · exact absurd rfl hI
    · rcases J.eq_bot_or_top with rfl | rfl
      · exact absurd rfl hJ
      · rw [top_inf_eq]
        exact fun hc => hJ hc
  · intro h
    exact h.2 (Ideal.span {booleanWitnessIdem 0}) (Ideal.span {booleanWitnessIdem 1})
      (booleanWitnessIdem_span_ne_bot 0) (booleanWitnessIdem_span_ne_bot 1)
      (booleanWitnessIdem_span_inf_eq_bot (by decide))

/-! ## Products (`MP_5` / `MP_6`)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000105`).

Uniformity is the archetypal property that dies at `|ι| = 2`, and for the *cheapest possible*
reason: the two principal left ideals `Ae` and `A(1 - e)` cut out by the coordinate idempotent
`e = (1, 0)` of `A = ℚ × ℚ` are both nonzero and meet in `0`.  There is no chain-condition split
here — this is the same `n = 2` break as the indecomposability family, not the
`MP_5`-true/`MP_6`-false pattern of the chain conditions. -/

/-- **`ℚ × ℚ` is not uniform.**  `A·(1,0)` and `A·(0,1)` are nonzero and disjoint. -/
theorem not_P_105_piPairWitness : ¬ P_105.left PiPairWitness.{u} := by
  rintro ⟨-, h⟩
  have hcompl := DartLean.isCompl_span_singleton_idempotent pairIdem_isIdempotentElem
  refine h (Ideal.span {pairIdem.{u}}) (Ideal.span {1 - pairIdem.{u}}) ?_ ?_
    (by simpa [disjoint_iff] using hcompl.disjoint)
  · simpa [Submodule.span_singleton_eq_bot] using pairIdem_ne_zero.{u}
  · simpa [Submodule.span_singleton_eq_bot, sub_eq_zero] using
      fun hc => pairIdem_ne_one.{u} hc.symm

/-- **`MP_5` is FALSE for `P_105`** already at `|ι| = 2`: `ℚ` is uniform (it is a field, so its
only nonzero ideal is `⊤`), but `ℚ × ℚ` is not. -/
@[dart_metaproperty]
theorem not_MP_5_P_105 : ¬ MP_5.{u} P_105 :=
  not_MP_5_of_qWitness_pair P_105_qWitness.{u} not_P_105_piPairWitness.{u}

end

section

universe u

open Polynomial in
end

/-- **Power series rings — REFUTED** (`METAPROP_000014`, DART-unrecorded).  The idealization
`R = ℚ[y] ⋉ (ℚ[y, y⁻¹] ⧸ ℚ[y])` is uniform, but in `R⟦X⟧` the principal ideals generated by
`V_r = Σ_t (0, y^{-(t+1)}) X^{r t}` (`r ≥ 1`) are independent, so `R⟦X⟧` has infinite uniform
dimension.  See `DartLean/Slop/Rings/R_100086/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_14_P_105.{u} : ¬ MP_14.{u} P_105 :=
  R_100086.powerSeriesOf.not_MP_14 (P_105.ulift_iff.mpr R_100086.P_105_left_R)
    (fun h => R_100086.not_P_105_left_RX (P_105.ulift_iff.mp h))

end DartLean
