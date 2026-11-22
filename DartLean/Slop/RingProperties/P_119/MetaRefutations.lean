module

public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.RingTheorems.T_375
public import DartLean.Slop.RingProperties.P_119.Def
public import DartLean.Slop.Rings.R_100248.Def
public import DartLean.Slop.Framework.LocalMetaProperty
public import Mathlib.Data.EReal.Inv
@[expose] public section

/-! # Hand-written refutations for `P_119` -/

namespace DartLean

/-- **Arbitrary corners — REFUTED.**  `e = 0` is a legal idempotent and `0·R·0` is the zero ring,
which is not local, hence not analytically normal; `ULift ℚ` is (`P_119_of_field`). -/
@[dart_metaproperty]
theorem not_MP_7_P_119.{u} : ¬ MP_7.{u} P_119 :=
  not_MP_7_of_requires_nontrivial (fun h => by obtain ⟨_, _, _⟩ := h; infer_instance)
    (PiLocalObstruction.P_119_of_field QWitness.{u})

open LocNonLocal in
/-- DaRT-unrecorded: `PROP_000119` does not satisfy `METAPROP_000009` (localization).
`R = k⟦x⟧⟦y⟧` is a complete normal local ring (`T_510`); `T = k⟦x⟧⟦y⟧[1/(x+y)]`
(`LocNonLocal.NLWitness`) is not local.
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_119.{u} : ¬ MP_9.{u} P_119 :=
  fun h => not_isLocalRing_nlWitness (T_375 (h (Submonoid.powers nlS) (P_119_base NLBase)))

section

universe u

/-! ### `MP_5`/`MP_6` (products) are **FALSE** for `P_119` -/

/-- **Finite products.**  DART-unrecorded (`METAPROP_000005` has no record for `PROP_000119`).

`PROP_000119` ("analytically normal") requires the ring *itself* to be local: `P_119`'s predicate is `∃ _ : IsLocalRing R, IsNormalRing (AdicCompletion 𝔪 R)`, so it
carries `IsLocalRing R` as its first component (recorded here as `T_375 : P_119 R → P_23 R`).

A product of two nontrivial rings is never local — it carries the nontrivial idempotent
`(1, 0)`, whereas a local ring has only the idempotents `0` and `1`
(`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`).  A field satisfies the property
(`PiLocalObstruction.P_119_of_field`), so `ℚ × ℚ` already refutes `MP_5` at `|ι| = 2`; no
infinite index set is needed.

Generic engine: `DartLean/Slop/Framework/LocalFamilyProducts.lean`
(`PiLocalObstruction.not_MP_5_of_isLocalRing_of_field`), shared with the other five members of the
local-completion family `P_115, P_119, P_120, P_129, P_143, P_150`. -/
@[dart_metaproperty]
theorem not_MP_5_P_119 : ¬ MP_5 P_119 :=
  PiLocalObstruction.not_MP_5_of_isLocalRing_of_field (fun h ↦ T_375 h)
    PiLocalObstruction.P_119_of_field

end

/-- **`MP_11` ("is local") is FALSE for `P_119` (analytically normal).**  DART-unrecorded.
`P_119` forces the ring itself to be local, so it cannot descend from the stalks of a non-local
ring: every stalk of `∏_ℕ 𝔽₂` (`BooleanWitness`) is the field `𝔽₂`, which is analytically normal
(`PiLocalObstruction.P_119_of_field`), while `∏_ℕ 𝔽₂` is not local.  Same shape as
`not_MP_11_P_120`. -/
@[dart_metaproperty]
theorem not_MP_11_P_119.{u} : ¬ MP_11.{u} P_119 :=
  not_MP_11_of_boolean_witness (B := BooleanWitness.{u}) BooleanWitness.boolean
    (fun {K} _ hK => by
      let _ : Field K := hK.toField
      exact PiLocalObstruction.P_119_of_field K)
    (fun ⟨_, hloc, _⟩ => not_isLocalRing_booleanWitness hloc)

/-- **Adic completion (`MP_13`) — REFUTED** (non-finitely-generated `I`).  DART-unrecorded.

`R = C ⋉ 𝔪_C` with `C = ℚ[x_k^{ℚ≥0} : k ∈ ℕ]_{𝔪₀}` (Puiseux algebra localized at the origin) has
idempotent maximal ideal, so `R̂ = R ⧸ 𝔪_R` is a field and `R` is analytically normal
(`R_100248.P_119_R`).  For `I_R = I ⊕ I`, `I = (x₀, x₁, …)`, the completion
`S = lim R ⧸ I_Rⁿ` contains `μ = (0, ∑ₖ xₖ^{k+1})` with `μ² = 0` and `μ ∉ 𝔪_S²` (de Smit–Lenstra,
Stacks 05JA), so `Ŝ` has a nonzero square-zero element and is not normal
(`R_100248.not_P_119_S`).  Engine: `DartLean/Slop/Rings/R_100248/`. -/
@[dart_metaproperty]
theorem not_MP_13_P_119.{u} : ¬ MP_13.{u} P_119 :=
  not_MP_13_of_adicCompletion_equiv.{0, u} R_100248.IR R_100248.IR_ne_top
    (RingEquiv.refl _) (P_119.ulift_iff.mpr R_100248.P_119_R)
    (fun h => R_100248.not_P_119_S (P_119.ulift_iff.mp h))

end DartLean
