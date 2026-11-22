module

public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_142.LocalizationProdR49
public import DartLean.Slop.Excellence.DimensionLEOneLocalJ0
public import DartLean.Slop.Rings.R_131.Dimension
public import DartLean.Slop.Rings.R_100217.Def
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.Rings.R_49.Properties
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
@[expose] public section

/-! # Hand-written refutations for `P_142` -/

namespace DartLean

/-- `PROP_000142` (J-0) does not pass to localizations (`METAPROP_000009`). Witness:
`ℝ × R_49` is J-0 (the clopen piece `Spec ℝ` is regular, `LocProdR49.P_142_B`), while its
localization away from the idempotent `(0, 1)` is `R_49 = ℝ[ε]/(ε²)`, which has empty regular
locus (`not_P_142_R_49`). -/
@[dart_metaproperty]
theorem not_MP_9_P_142.{u} : ¬ MP_9.{u} P_142 :=
  LocProdR49.localizationOf.not_MP_9 (P_142.ulift_iff.mpr LocProdR49.P_142_B)
    (fun h => not_P_142_R_49 (P_142.ulift_iff.mp h))

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000142`).  Both are **false**, for the single reason that kills every
`commutative_only` DART property at once.

`PROP_000142` ("J-0") is `commutative_only: true` in DART and is built here via
`SymmetricRingProperty.ofCommRingProperty`, so `P_142.left R` forces `IsMulCommutative R`.  The
witness ring is `QWitness.{u}` (`ULift ℚ`, a field, hence J-0 by `P_142_of_field`), which is nontrivial; but `Matrix (Fin 2) (Fin 2) R` is **never**
commutative once `R` is nontrivial (`not_isMulCommutative_matrix_two`: the matrix units satisfy
`E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that ring at `n = 2`, and
`MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita equivalent to
`Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: commutativity is the standard example of a
**non**-Morita-invariant property (Lam, *Lectures on Modules and Rings*, §18), so no property
whose defining condition includes it can be Morita invariant or matrix-stable. -/

/-- **`MP_11` (local-global) is FALSE for `P_142` (J-0).**  DART-unrecorded.  Witness `RING_000131`
(Akizuki/Nagata's one-dimensional Noetherian domain with a cusp at every closed point).  It is a
domain of Krull dimension `1` (`R_131_krullDim_eq`), so every localization at a prime is a
local domain of dimension `≤ 1`, whose generic point is open and regular — J-0
(`P_142_localization_of_dimensionLEOne`, `DartLean/Slop/Excellence/DimensionLEOneLocalJ0.lean`).  But its
singular locus is dense (every closed point is singular and `⋂ᵢ 𝔮ᵢ = 0`), so `R_131` itself is not
J-0 (`not_P_142_R_131`). -/
@[dart_metaproperty]
theorem not_MP_11_P_142.{u} : ¬ MP_11.{u} P_142 := by
  intro h
  have hdim : Ring.DimensionLEOne R_131 :=
    ⟨fun {p} hp0 hp => (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp
      (Ring.krullDimLE_iff.mpr ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_131_krullDim_eq).le)) p hp0 hp⟩
  have : Ring.DimensionLEOne (ULift.{u} R_131) := .of_ringEquiv ULift.ringEquiv
  have : IsDomain (ULift.{u} R_131) := ULift.ringEquiv.toMulEquiv.isDomain
  exact not_P_142_R_131 (P_142.ulift_iff.mp
    (h (R := ULift.{u} R_131) fun 𝔭 _ => P_142_localization_of_dimensionLEOne _ 𝔭))

/-- **`MP_14` (power series) is FALSE for `P_142` (J-0).**  DART-unrecorded.  Witness
`R = ℚ⟦t⟧ ⋉ ⨁ᵢ ℚ⟦t⟧ ⧸ (tⁱ)` (`R_100217`, in
`DartLean/Slop/Rings/R_100217/Def.lean`).  `R` is J-0: on `D((t, 0))` the
torsion module dies, every stalk is a field (`R_100217.P_142_R`).  But
`g = Σᵢ (0, eᵢ) Xⁱ ∈ R⟦X⟧` squares to zero and anything killing it is itself square-zero, so `g`
survives in every stalk and `R⟦X⟧` has empty regular locus
(`R_100217.regularLocus_RX_eq_empty`). -/
@[dart_metaproperty]
theorem not_MP_14_P_142.{u} : ¬ MP_14.{u} P_142 :=
  R_100217.powerSeriesOf.not_MP_14 (P_142.ulift_iff.mpr R_100217.P_142_R)
    (fun h => R_100217.not_P_142_RX (P_142.ulift_iff.mp h))

end DartLean
