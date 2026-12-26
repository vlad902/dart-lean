module

public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.RingTheorems.T_367
public import DartLean.Slop.Rings.R_100171.Def
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.RingProperties.P_143.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_100212.Def
public import Mathlib.RingTheory.PicardGroup
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

/-! # Hand-written refutations for `P_143` -/

namespace DartLean

open LocNonLocal

/-- DaRT-unrecorded: `PROP_000143` does not satisfy `METAPROP_000009` (localization).
`R = k⟦x⟧⟦y⟧` is a complete local ring (`isAdicComplete_maximalIdeal_powerSeries`); `T =
k⟦x⟧⟦y⟧[1/(x+y)]` (`LocNonLocal.NLWitness`) is not local.
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_143.{u} : ¬ MP_9.{u} P_143 :=
  fun h => not_isLocalRing_nlWitness (T_367 (h (Submonoid.powers nlS) (P_143_base NLBase)))

/-- DaRT-unrecorded: `PROP_000143` (complete local, **no Noetherian hypothesis**, as DaRT states
it) does not satisfy `METAPROP_000004` (quotients).  `R_100171 = (k ⋉ k^ℕ)⟦X⟧` is complete local
(`P_143_R_100171`), but its quotient by the non-closed ideal
`I = (eᵢ - X eᵢ₊₁)` is not `𝔪`-adically Hausdorff (`e₀ ∈ ⋂ₙ (𝔪ⁿ + I) ∖ I`,
`R_100171.not_P_143_quotient`).  Engine:
`DartLean/Slop/Rings/R_100171/Def.lean`.  The Noetherian-restricted positive statement
is `P_143_quotient_of_isNoetherianRing`. -/
@[dart_metaproperty]
theorem not_MP_4_P_143.{u} : ¬ MP_4.{u} P_143 := by
  obtain ⟨prm⟩ := R_100171.Param.nonempty.{u}
  exact ImageOf.not_MP_4.{u, u} (A := R_100171.Q prm) (B := R_100171 prm)
    ⟨Ideal.Quotient.mk _, Ideal.Quotient.mk_surjective⟩
    (P_143.ulift_iff.mpr (P_143_R_100171 prm))
    (fun h => R_100171.not_P_143_quotient (P_143.ulift_iff.mp h))

section

universe u

theorem P_143_qWitness : P_143 QWitness.{u} := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [show IsLocalRing.maximalIdeal QWitness.{u} = ⊥ from IsLocalRing.maximalIdeal_eq_bot]
  infer_instance

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000143`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsLocalRing` witness inside the predicate forces `Nontrivial`, so the zero
ring fails `P_143` and `MP_7 P_143` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_143 : ¬ MP_7 P_143 :=
  not_MP_7_of_requires_nontrivial (P := P_143)
    (fun h => haveI := h.2.1; inferInstance) P_143_qWitness

/-- **Finite products.**  DART-unrecorded (`METAPROP_000005` has no record for `PROP_000143`).

`PROP_000143` ("complete local") requires the ring *itself* to be local: `P_143`'s predicate is `∃ _ : IsLocalRing R, IsAdicComplete 𝔪 R`, so it carries `IsLocalRing R`
as its first component (recorded here as `T_367 : P_143 R → P_23 R`).

A product of two nontrivial rings is never local — it carries the nontrivial idempotent
`(1, 0)`, whereas a local ring has only the idempotents `0` and `1`
(`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`).  A field satisfies the property
(`PiLocalObstruction.P_143_of_field`), so `ℚ × ℚ` already refutes `MP_5` at `|ι| = 2`; no
infinite index set is needed.

Generic engine: `DartLean/Slop/Framework/LocalFamilyProducts.lean`
(`PiLocalObstruction.not_MP_5_of_isLocalRing_of_field`), shared with the other five members of the
local-completion family `P_115, P_119, P_120, P_129, P_143, P_150`. -/
@[dart_metaproperty]
theorem not_MP_5_P_143 : ¬ MP_5 P_143 :=
  PiLocalObstruction.not_MP_5_of_isLocalRing_of_field (fun h ↦ T_367 h)
    PiLocalObstruction.P_143_of_field

end

/-- **`MP_11` ("is local") is FALSE for `P_143`.**  DART-unrecorded.  `P_143` forces the ring
itself to be local, so it can never descend from the stalks of a non-local ring: every stalk of
the Boolean ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is the field `𝔽₂`, which has `P_143`
(`PiLocalObstruction.P_143_of_field`), while `∏_ℕ 𝔽₂` is not local
(`not_isLocalRing_booleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_143.{u} : ¬ MP_11.{u} P_143 :=
  not_MP_11_of_boolean_witness (B := BooleanWitness.{u}) BooleanWitness.boolean
    (fun {K} _ hK => by
      let _ : Field K := hK.toField
      exact PiLocalObstruction.P_143_of_field K)
    (fun h => not_isLocalRing_booleanWitness (T_367 h))

/-- **`MP_13` (adic completion) is FALSE for `P_143`**.  `R_100212 = k + X·(k^ℕ)⟦X⟧` is
complete local; along `I = (X eᵢ : i)` its completion contains `κ ≠ 0` divisible by every `Xⁿ`,
so the completion is not `𝔪`-adically Hausdorff.  See `DartLean/Slop/Rings/R_100212/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_13_P_143 : ¬ MP_13.{u} P_143 := fun h =>
  R_100212.not_P_143_completion (ULift.{u} ℚ)
    (h (R_100212.I _) (R_100212.I_ne_top _) (P_143_R_100212 ⟨_⟩))

end DartLean
