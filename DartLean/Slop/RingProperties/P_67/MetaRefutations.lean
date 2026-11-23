module

public import DartLean.Slop.Rings.R_64.P_67
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_66.Properties
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Rings.R_77.Properties
public import Mathlib.RingTheory.DedekindDomain.PID
public import DartLean.Slop.Rings.R_100209.Def
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.RingTheorems.T_227
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Henselian
public import DartLean.Slop.Rings.R_100161.Def
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic

@[expose] public section

/-! # Hand-written refutations for `P_67` (Bézout) -/

namespace DartLean

/-- `PROP_000067` (Bézout) does not pass to the centre (`METAPROP_000010`). Witness:
`End_C(C^ℕ)` for `C = ULift R_64` is left Bézout (`R_100161.isBezout_end`, via the
even/odd splitting and `IsBezout.of_splitting_pair`) with centre `C`
(`R_100161.centerEquiv`), and `R_64` is not Bézout (`not_P_67_left_R_64`). -/
@[dart_metaproperty]
theorem not_MP_10_P_67.{u} : ¬ MP_10.{u} P_67 :=
  R_100161.not_MP_10_P_67_of (ULift.{u} R_64)
    (fun h => not_P_67_left_R_64 (P_67.ulift_iff.mp h))

/-- `PROP_000067` (Bézout) does not pass to full corners (`METAPROP_000008`). Witness:
`M₂(A₁(ℚ))` (`A₁ = R_66`, the first Weyl algebra) is left Bézout (McConnell–Robson 7.11.7,
`R_66.isBezout_matrix`), and its full corner at `E₀₀` is `A₁(ℚ)`, which is not
(`not_P_67_left_R_66`, Stafford's ideal). -/
@[dart_metaproperty]
theorem not_MP_8_P_67.{u} : ¬ MP_8.{u} P_67 :=
  (MatrixPatterns.fullCornerOf (B := R_66) (n := 2) (by norm_num)).not_MP_8
    (P_67.ulift_iff.mpr P_67_left_matrix_R_66)
    (fun h => not_P_67_left_R_66 (P_67.ulift_iff.mp h))

section

universe u

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000067`).  **`MP_14 P_67` is false**, and the witness is the smallest possible one:
any **DVR**.  Take `PSDvrWitness = (ULift ℚ)⟦t⟧` (`DartLean/Slop/PowerSeries/PowerSeriesPrincipal.lean`), a
discrete valuation ring, hence a PID — so it is a principal ideal ring, a Bézout domain, left
hereditary, semihereditary and a free ideal ring all at once.  Its power series ring
`k⟦t⟧⟦X⟧ = k⟦t, X⟧` is a **two**-dimensional regular local ring, and the finitely generated ideal
`(t, X)` is not principal (`not_isPrincipal_psBadIdeal`) — the exact power-series analogue of
"`(2, X)` is not principal in `ℤ[X]`", reflecting the dimension jump `dim R⟦X⟧ = dim R + 1`.

**A field is *not* a witness here**, unlike almost everywhere else in this column: `k⟦X⟧` is a DVR,
so every property in this family survives over a field.  The failure genuinely needs a base ring of
Krull dimension `≥ 1`. -/

/-- **Power series rings — REFUTED.**  `k⟦t⟧` is Bézout (it is a PID), `k⟦t⟧⟦X⟧` is not: `(t, X)`
is a two-generated ideal that is not principal. -/
@[dart_metaproperty]
theorem not_MP_14_P_67 : ¬ MP_14.{u} P_67 := by
  intro h
  have hW : P_67.left PSDvrWitness.{u} := by
    dsimp [P_67, RingProperty.left]; infer_instance
  have hS : IsBezout (PowerSeries PSDvrWitness.{u}) := h (R := PSDvrWitness.{u}) hW
  refine not_isPrincipal_psBadIdeal ?_
  rw [psBadIdeal_eq]
  exact IsBezout.iff_span_pair_isPrincipal.mp hS _ _

end

/-- A localization at a prime of a Dedekind domain is a PID, hence Bézout. -/
theorem P_67_localization_atPrime_of_isDedekindDomain {R : Type u} [CommRing R]
    [IsDedekindDomain R] (𝔭 : Ideal R) [𝔭.IsPrime] : P_67.left (Localization.AtPrime 𝔭) := by
  have : IsDedekindDomain (Localization.AtPrime 𝔭) :=
    IsLocalization.isDedekindDomain R 𝔭.primeCompl_le_nonZeroDivisors _
  have : IsPrincipalIdealRing (Localization.AtPrime 𝔭) :=
    IsPrincipalIdealRing.of_finite_maximals
      ((Set.finite_singleton (IsLocalRing.maximalIdeal _)).subset
        fun _ hI => IsLocalRing.eq_maximalIdeal hI)
  exact (inferInstance : IsBezout (Localization.AtPrime 𝔭))

/-- **`MP_11` (locality) fails for `P_67`** (Bézout), DART-unrecorded.  `ℤ[√-5]` is a
Dedekind domain, so every stalk is a DVR or a field (Bézout), but it is not a PID, hence (being
Noetherian) not Bézout.  Same witness as `not_MP_11_P_114`; `BooleanWitness` is useless here (von
Neumann regular rings are Bézout). -/
@[dart_metaproperty]
theorem not_MP_11_P_67 : ¬ MP_11.{u} P_67 := by
  intro h
  have : IsDedekindDomain R_77 := P_111_R_77.2
  have : IsDedekindDomain (ULift.{u} R_77) :=
    IsDedekindDomain.of_bijective (ULift.ringEquiv.symm : R_77 ≃+* ULift.{u} R_77).toRingHom
      (ULift.ringEquiv.symm : R_77 ≃+* ULift.{u} R_77).bijective
  exact not_P_67_left_R_77 (P_67.ulift_iff.mp
    (h fun 𝔭 _ => P_67_localization_atPrime_of_isDedekindDomain 𝔭))

/-! ### Adic completion (`MP_13`) — **FALSE**

Witness: DART's `R_168` (eventually constant sequences in `ℤ`) completed at `(2)`
(`DartLean/Slop/Rings/R_100209/Def.lean`).  `R_168` is Bézout (coordinatewise gcd) and Rickart, hence
Bézout.  Its completion is the ring of `2`-adically convergent sequences, where `F = (2^{2i+1})`,
`G = (2^{2i+2(i mod 2)})` admit no `r` with `r F ∈ (G)`, `(1 - r) G ∈ (F)` (valuations of `F`, `G`
alternate in order near `∞`), and `(P)` for `P = (2^i [i even])` is not projective. -/
@[dart_metaproperty]
theorem not_MP_13_P_67.{u} : ¬ MP_13.{u} P_67 :=
  not_MP_13_of_adicCompletion_equiv.{0, u} R_100209.I2 R_100209.I2_ne_top
    (RingEquiv.refl _) R_100209.isBezout_ulift
    (fun h => R_100209.not_P_104_ulift (T_227 ⟨h, fun I _ _ hx r => I.mul_mem_right r hx⟩))

end DartLean
