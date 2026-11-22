module

public import DartLean.Slop.RingProperties.P_120.Def
public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.RingTheorems.T_466
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Rings.R_100248.Def
public import Mathlib.Data.EReal.Inv
@[expose] public section

/-! # Hand-written refutations for `P_120` -/

namespace DartLean

/-- **Arbitrary corners — REFUTED.**  `e = 0` is a legal idempotent and `0·R·0` is the zero ring,
which is not local, hence not analytically unramified; `ULift ℚ` is (`P_120_of_field`). -/
@[dart_metaproperty]
theorem not_MP_7_P_120.{u} : ¬ MP_7.{u} P_120 :=
  not_MP_7_of_requires_nontrivial (fun h => by obtain ⟨_, _, _⟩ := h; infer_instance)
    (PiLocalObstruction.P_120_of_field QWitness.{u})

open LocNonLocal in
/-- DaRT-unrecorded: `PROP_000120` does not satisfy `METAPROP_000009` (localization).
`R = k⟦x⟧⟦y⟧` is complete and reduced (`P_120_of_P_119`); `T = k⟦x⟧⟦y⟧[1/(x+y)]`
(`LocNonLocal.NLWitness`) is not local.
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_120.{u} : ¬ MP_9.{u} P_120 :=
  fun h => not_isLocalRing_nlWitness (T_466 (h (Submonoid.powers nlS) (P_120_base NLBase)))

/-- **Finite products.**  DART-unrecorded (`METAPROP_000005` has no record for `PROP_000120`).

`PROP_000120` ("analytically unramified") requires the ring *itself* to be local: `P_120`'s predicate is `∃ _ : IsLocalRing R, IsReduced (AdicCompletion 𝔪 R)`, so it carries
`IsLocalRing R` as its first component (recorded here as `T_466 : P_120 R → P_23 R`).

A product of two nontrivial rings is never local — it carries the nontrivial idempotent
`(1, 0)`, whereas a local ring has only the idempotents `0` and `1`
(`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`).  A field satisfies the property
(`PiLocalObstruction.P_120_of_field`), so `ℚ × ℚ` already refutes `MP_5` at `|ι| = 2`; no
infinite index set is needed.

Generic engine: `DartLean/Slop/Framework/LocalFamilyProducts.lean`
(`PiLocalObstruction.not_MP_5_of_isLocalRing_of_field`), shared with the other five members of the
local-completion family `P_115, P_119, P_120, P_129, P_143, P_150`. -/
@[dart_metaproperty]
theorem not_MP_5_P_120 : ¬ MP_5 P_120 :=
  PiLocalObstruction.not_MP_5_of_isLocalRing_of_field (fun h ↦ T_466 h)
    PiLocalObstruction.P_120_of_field

/-- **`MP_11` ("is local") is FALSE for `P_120`.**  DART-unrecorded.  `P_120` forces the ring
itself to be local, so it can never descend from the stalks of a non-local ring: every stalk of
the Boolean ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is the field `𝔽₂`, which has `P_120`
(`PiLocalObstruction.P_120_of_field`), while `∏_ℕ 𝔽₂` is not local
(`not_isLocalRing_booleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_120.{u} : ¬ MP_11.{u} P_120 :=
  not_MP_11_of_boolean_witness (B := BooleanWitness.{u}) BooleanWitness.boolean
    (fun {K} _ hK => by
      let _ : Field K := hK.toField
      exact PiLocalObstruction.P_120_of_field K)
    (fun h => not_isLocalRing_booleanWitness (T_466 h))

/-- **Adic completion (`MP_13`) — REFUTED** (non-finitely-generated `I`).  DART-unrecorded.

Same witness as `not_MP_13_P_119`: `R = C ⋉ 𝔪_C` (`C` the Puiseux algebra localized at the
origin) has idempotent maximal ideal, so `R̂` is a field (`R_100248.P_120_R`); the
`I_R`-adic completion `S` has `μ` with `μ² = 0`, `μ ∉ 𝔪_S²` (de Smit–Lenstra, Stacks 05JA), so the
image of `μ` in `Ŝ` is a nonzero nilpotent (`R_100248.not_P_120_S`).
Engine: `DartLean/Slop/Rings/R_100248/`. -/
@[dart_metaproperty]
theorem not_MP_13_P_120.{u} : ¬ MP_13.{u} P_120 :=
  not_MP_13_of_adicCompletion_equiv.{0, u} R_100248.IR R_100248.IR_ne_top
    (RingEquiv.refl _) (P_120.ulift_iff.mpr R_100248.P_120_R)
    (fun h => R_100248.not_P_120_S (P_120.ulift_iff.mp h))

end DartLean
