module

public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.RingTheorems.T_397
public import DartLean.Slop.Framework.LocalMetaProperty
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

/-! # Hand-written refutations for `P_150` -/

namespace DartLean

open LocNonLocal

/-- DaRT-unrecorded: `PROP_000150` does not satisfy `METAPROP_000009` (localization).
`R = k⟦x⟧⟦y⟧` is complete, hence Henselian (`T_396`); `T = k⟦x⟧⟦y⟧[1/(x+y)]`
(`LocNonLocal.NLWitness`) is not local.
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_150.{u} : ¬ MP_9.{u} P_150 :=
  fun h => not_isLocalRing_nlWitness (T_397 (h (Submonoid.powers nlS) (P_150_base NLBase)))

section

universe u

theorem P_150_qWitness : P_150 QWitness.{u} := by dsimp [P_150]; exact ⟨inferInstance, inferInstance⟩

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000150`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `HenselianLocalRing` extends `IsLocalRing`, so the zero
ring fails `P_150` and `MP_7 P_150` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_150 : ¬ MP_7 P_150 :=
  not_MP_7_of_requires_nontrivial (P := P_150)
    (fun h => haveI := h.2; inferInstance) P_150_qWitness

/-! ### `MP_5`/`MP_6` (products) are **FALSE** for `P_150` -/

/-- **Finite products.**  DART-unrecorded (`METAPROP_000005` has no record for `PROP_000150`).

`PROP_000150` ("Henselian local") requires the ring *itself* to be local: `HenselianLocalRing R` is a class extending `IsLocalRing R` (recorded here as
`T_397 : P_150 R → P_23 R`).

A product of two nontrivial rings is never local — it carries the nontrivial idempotent
`(1, 0)`, whereas a local ring has only the idempotents `0` and `1`
(`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`).  A field satisfies the property
(`PiLocalObstruction.P_150_of_field`), so `ℚ × ℚ` already refutes `MP_5` at `|ι| = 2`; no
infinite index set is needed.

Generic engine: `DartLean/Slop/Framework/LocalFamilyProducts.lean`
(`PiLocalObstruction.not_MP_5_of_isLocalRing_of_field`), shared with the other five members of the
local-completion family `P_115, P_119, P_120, P_129, P_143, P_150`.

**Relation to DART's own record.** DART records `METAPROP_000006` as **false** for `PROP_000150`,
with counterexample `RING_000057` = `∏_{i=1}^∞ 𝔽₂`. The product refutation below therefore
*confirms* a recorded DART fact (by a cheaper route: two copies of `ℚ` suffice, no infinite product
needed).
`METAPROP_000005` is unrecorded, and the finite-product statement proved here is strictly
stronger — DART could record `METAPROP_000005 = false` for `PROP_000150` with the two-factor
witness `𝔽₂ × 𝔽₂`, which then implies its existing `METAPROP_000006` row. -/
@[dart_metaproperty]
theorem not_MP_5_P_150 : ¬ MP_5 P_150 :=
  PiLocalObstruction.not_MP_5_of_isLocalRing_of_field (fun h ↦ T_397 h)
    PiLocalObstruction.P_150_of_field

end

/-- **`MP_11` ("is local") is FALSE for `P_150`.**  DART-unrecorded.  `P_150` forces the ring
itself to be local, so it can never descend from the stalks of a non-local ring: every stalk of
the Boolean ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is the field `𝔽₂`, which has `P_150`
(`PiLocalObstruction.P_150_of_field`), while `∏_ℕ 𝔽₂` is not local
(`not_isLocalRing_booleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_150.{u} : ¬ MP_11.{u} P_150 :=
  not_MP_11_of_boolean_witness (B := BooleanWitness.{u}) BooleanWitness.boolean
    (fun {K} _ hK => by
      let _ : Field K := hK.toField
      exact PiLocalObstruction.P_150_of_field K)
    (fun h => not_isLocalRing_booleanWitness (T_397 h))

end DartLean
