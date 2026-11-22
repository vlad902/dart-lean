module

public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.RingTheorems.T_282
public import DartLean.Slop.Framework.LocalMetaProperty
public import Mathlib.Data.EReal.Inv

@[expose] public section

/-! # Hand-written refutations for `P_115` -/

namespace DartLean

open LocNonLocal

/-- DaRT-unrecorded: `PROP_000115` does not satisfy `METAPROP_000009` (localization).
`R = k⟦x⟧⟦y⟧` is regular local; `T = k⟦x⟧⟦y⟧[1/(x+y)]` (`LocNonLocal.NLWitness`) is not local (the
maps `y ↦ 0` and `x ↦ 0` into fraction fields kill `y/(x+y)` resp. `x/(x+y)`, which sum to `1`).
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_115.{u} : ¬ MP_9.{u} P_115 :=
  fun h => not_isLocalRing_nlWitness (T_282 (h (Submonoid.powers nlS) (P_115_base NLBase)))

section

universe u

theorem P_115_qWitness : P_115 QWitness.{u} := by dsimp [P_115]; exact ⟨inferInstance, inferInstance⟩

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000115`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `IsRegularLocalRing` extends `IsLocalRing`, which forces `Nontrivial`, so the zero
ring fails `P_115` and `MP_7 P_115` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_115 : ¬ MP_7 P_115 :=
  not_MP_7_of_requires_nontrivial (P := P_115)
    (fun h => haveI := h.2; inferInstance) P_115_qWitness

/-! ### `MP_5`/`MP_6` (products) are **FALSE** for `P_115` -/

/-- **Finite products.**  DART-unrecorded (`METAPROP_000005` has no record for `PROP_000115`).

`PROP_000115` ("regular local") requires the ring *itself* to be local: `IsRegularLocalRing R` is a class extending `IsLocalRing R`, so localness is part of the
definition (recorded here as `T_282 : P_115 R → P_23 R`).

A product of two nontrivial rings is never local — it carries the nontrivial idempotent
`(1, 0)`, whereas a local ring has only the idempotents `0` and `1`
(`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`).  A field satisfies the property
(`PiLocalObstruction.P_115_of_field`), so `ℚ × ℚ` already refutes `MP_5` at `|ι| = 2`; no
infinite index set is needed.

Generic engine: `DartLean/Slop/Framework/LocalFamilyProducts.lean`
(`PiLocalObstruction.not_MP_5_of_isLocalRing_of_field`), shared with the other five members of the
local-completion family `P_115, P_119, P_120, P_129, P_143, P_150`. -/
@[dart_metaproperty]
theorem not_MP_5_P_115 : ¬ MP_5 P_115 :=
  PiLocalObstruction.not_MP_5_of_isLocalRing_of_field (fun h ↦ T_282 h)
    PiLocalObstruction.P_115_of_field

end

/-- **`MP_11` ("is local") is FALSE for `P_115`.**  DART-unrecorded.  `P_115` forces the ring
itself to be local, so it can never descend from the stalks of a non-local ring: every stalk of
the Boolean ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is the field `𝔽₂`, which has `P_115`
(`PiLocalObstruction.P_115_of_field`), while `∏_ℕ 𝔽₂` is not local
(`not_isLocalRing_booleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_115.{u} : ¬ MP_11.{u} P_115 :=
  not_MP_11_of_boolean_witness (B := BooleanWitness.{u}) BooleanWitness.boolean
    (fun {K} _ hK => by
      let _ : Field K := hK.toField
      exact PiLocalObstruction.P_115_of_field K)
    (fun h => not_isLocalRing_booleanWitness (T_282 h))

end DartLean
