module

public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.RingTheorems.T_361
public import DartLean.Slop.Framework.LocalMetaProperty
@[expose] public section

/-! # Hand-written refutations for `P_129` -/

namespace DartLean

/-- **Arbitrary corners — REFUTED.**  `e = 0` is a legal idempotent and `0·R·0` is the zero ring,
which is not local, hence not a local complete intersection; `ULift ℚ` is (`P_129_of_field`). -/
@[dart_metaproperty]
theorem not_MP_7_P_129.{u} : ¬ MP_7.{u} P_129 :=
  not_MP_7_of_requires_nontrivial (fun h => by obtain ⟨_, h⟩ := h; exact h.toNontrivial)
    (PiLocalObstruction.P_129_of_field QWitness.{u})

open LocNonLocal in
/-- DaRT-unrecorded: `PROP_000129` does not satisfy `METAPROP_000009` (localization).
`R = k⟦x⟧⟦y⟧` is regular, hence a complete intersection (`T_287`); `T = k⟦x⟧⟦y⟧[1/(x+y)]`
(`LocNonLocal.NLWitness`) is not local.
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_129.{u} : ¬ MP_9.{u} P_129 :=
  fun h => not_isLocalRing_nlWitness (T_361 (h (Submonoid.powers nlS) (P_129_base NLBase))).2

/-! ### `MP_5`/`MP_6` (products) are **FALSE** for `P_129` -/

/-- **Finite products.**  DART-unrecorded (`METAPROP_000005` has no record for `PROP_000129`).

`PROP_000129` ("local complete intersection") requires the ring *itself* to be local: `IsCompleteIntersectionLocalRing R` is by definition a *Noetherian local* ring satisfying a
numeric identity, so localness is part of the definition (recorded here as the second half of
`T_361 : P_129 R → P_121 R ∧ P_23 R`).  Note this property was briefly mis-grouped with the
`Spec`-disjoint-union family (`P_116`, `P_121`, …), where `MP_5` is a plausible *true*; it is not
of that shape — `R` itself must be local, so it belongs with `P_115`/`P_143`.

A product of two nontrivial rings is never local — it carries the nontrivial idempotent
`(1, 0)`, whereas a local ring has only the idempotents `0` and `1`
(`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`).  A field satisfies the property
(`PiLocalObstruction.P_129_of_field`), so `ℚ × ℚ` already refutes `MP_5` at `|ι| = 2`; no
infinite index set is needed.

Generic engine: `DartLean/Slop/Framework/LocalFamilyProducts.lean`
(`PiLocalObstruction.not_MP_5_of_isLocalRing_of_field`), shared with the other five members of the
local-completion family `P_115, P_119, P_120, P_129, P_143, P_150`. -/
@[dart_metaproperty]
theorem not_MP_5_P_129 : ¬ MP_5 P_129 :=
  PiLocalObstruction.not_MP_5_of_isLocalRing_of_field (fun h ↦ (T_361 h).2)
    PiLocalObstruction.P_129_of_field

/-- **`MP_11` ("is local") is FALSE for `P_129`.**  DART-unrecorded.  `P_129` forces the ring
itself to be local, so it can never descend from the stalks of a non-local ring: every stalk of
the Boolean ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is the field `𝔽₂`, which has `P_129`
(`PiLocalObstruction.P_129_of_field`), while `∏_ℕ 𝔽₂` is not local
(`not_isLocalRing_booleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_129.{u} : ¬ MP_11.{u} P_129 :=
  not_MP_11_of_boolean_witness (B := BooleanWitness.{u}) BooleanWitness.boolean
    (fun {K} _ hK => by
      let _ : Field K := hK.toField
      exact PiLocalObstruction.P_129_of_field K)
    (fun h => not_isLocalRing_booleanWitness ((T_361 h).2))

end DartLean
