module

public import DartLean.Slop.Rings.R_100151.Def
public import DartLean.Slop.Rings.R_100209.Def
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Rings.R_103.Properties
public import DartLean.Slop.Localization.LocalizationULift
public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.Rings.R_207.P_generated
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.RingTheory.Henselian

@[expose] public section

/-! # Hand-written metaproperty refutations for `P_71` -/

namespace DartLean

/-- `MP_10` (centre) fails for `P_71`. DART-unrecorded. Witness: `W = Tᵒᵖ` for the triangular
ring `T = [[ℚ(X)[Y] × ℚ(Y)[X], ℚ(X,Y)²], [0, ℚ(X,Y)]]` (`DartLean/Slop/
DartLean/Slop/Rings/R_100151/Def.lean`): `W` is left hereditary, hence left semihereditary, while
`Z(T) ≅ ℚ[X, Y] = R_207` is not semihereditary (`not_P_71_left_R_207`). -/
@[dart_metaproperty]
theorem not_MP_10_P_71.{u} : ¬ MP_10.{u} P_71 :=
  R_100151.not_MP_10_of (P_71.ulift_iff.mpr R_100151.P_71_left_W)
    (fun h => not_P_71_left_R_207 (P_71.ulift_iff.mp h))

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000071`).  **`MP_14 P_71` is false**, and the witness is the smallest possible one:
any **DVR**.  Take `PSDvrWitness = (ULift ℚ)⟦t⟧` (`DartLean/Slop/PowerSeries/PowerSeriesPrincipal.lean`), a
discrete valuation ring, hence a PID — so it is a principal ideal ring, a Bézout domain, left
hereditary, semihereditary and a free ideal ring all at once.  Its power series ring
`k⟦t⟧⟦X⟧ = k⟦t, X⟧` is a **two**-dimensional regular local ring, and the finitely generated ideal
`(t, X)` is not principal (`not_isPrincipal_psBadIdeal`) — the exact power-series analogue of
"`(2, X)` is not principal in `ℤ[X]`", reflecting the dimension jump `dim R⟦X⟧ = dim R + 1`.

**A field is *not* a witness here**, unlike almost everywhere else in this column: `k⟦X⟧` is a DVR,
so every property in this family survives over a field.  The failure genuinely needs a base ring of
Krull dimension `≥ 1`. -/

/-- **Power series rings — REFUTED.**  Same witness and same mechanism as `not_MP_14_P_70`; the
offending ideal `(t, X)` is finitely generated (`psBadIdeal_fg`), so semihereditariness is already
enough to be contradicted. -/
@[dart_metaproperty]
theorem not_MP_14_P_71 : ¬ MP_14.{u} P_71 := by
  intro h
  have hW : P_71.left PSDvrWitness.{u} := fun I _ => projective_ideal_of_isPrincipalIdealRing I
  exact not_projective_psBadIdeal (h (R := PSDvrWitness.{u}) hW psBadIdeal psBadIdeal_fg)

/-! ### Adic completion (`MP_13`) — **FALSE**

Witness: DART's `R_168` (eventually constant sequences in `ℤ`) completed at `(2)`
(`DartLean/Slop/Rings/R_100209/Def.lean`).  `R_168` is Bézout (coordinatewise gcd) and Rickart, hence
semihereditary (`T_591`).  Its completion is the ring of `2`-adically convergent sequences, where `F = (2^{2i+1})`,
`G = (2^{2i+2(i mod 2)})` admit no `r` with `r F ∈ (G)`, `(1 - r) G ∈ (F)` (valuations of `F`, `G`
alternate in order near `∞`), and `(P)` for `P = (2^i [i even])` is not projective. -/
@[dart_metaproperty]
theorem not_MP_13_P_71.{u} : ¬ MP_13.{u} P_71 :=
  not_MP_13_of_adicCompletion_equiv.{0, u} R_100209.I2 R_100209.I2_ne_top
    (RingEquiv.refl _) (T_591 ⟨R_100209.P_72_ulift, R_100209.isBezout_ulift⟩)
    R_100209.not_P_71_ulift

/-! ### Local property (`MP_11`) — **REFUTED** -/

/-- **`MP_11` fails for `PROP_000071` (semihereditary).** DART-unrecorded. Witness:
`RING_000103` (Hochster's ring). Every localization at a prime is a valuation domain, hence a
Rickart Bézout ring, hence semihereditary (`P_71_left_localization_R_103`, via `T_591`); but
`R_103` is not even Rickart (`not_P_71_left_R_103`, via `T_59`). -/
@[dart_metaproperty]
theorem not_MP_11_P_71.{u} : ¬ MP_11.{u} P_71 := fun h =>
  not_P_71_left_R_103 <| P_71.ulift_iff.{0, u}.mp <| h (R := ULift.{u} R_103) fun 𝔭 _ =>
    P_71.transfer (locULiftEquiv 𝔭).symm (P_71_left_localization_R_103 _)

end DartLean
