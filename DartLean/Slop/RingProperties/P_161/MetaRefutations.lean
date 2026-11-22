module

public import DartLean.Slop.RingProperties.P_161.Meta
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.RingProperties.P_160.Meta
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Hand-written refutations for `P_161` -/

namespace DartLean

/-- **Arbitrary corners — REFUTED.**  `e = 0` is a legal idempotent and `0·R·0` is the zero ring,
which is not a domain; `(ULift ℚ)⟦X⟧` satisfies `P_161` (`P_161_qPowerSeries`). -/
@[dart_metaproperty]
theorem not_MP_7_P_161.{u} : ¬ MP_7.{u} P_161 :=
  not_MP_7_of_requires_nontrivial
    (fun h => by obtain ⟨_, _, _⟩ := h; infer_instance)
    P_161_qPowerSeries.{u}

/-- **Finite products — REFUTED.**  `k⟦X⟧ × k⟦X⟧` is a product of two complete DVRs that is not
one.

As for `P_160`, `PROP_000161`'s predicate opens with `∃ _ : IsDomain R`, and a product of two
nontrivial rings is never a domain (`e·(1 - e) = 0` for the coordinate idempotent `e = (1, 0)`),
so no completeness theory enters the argument.

Engine: `PiDomainObstruction.not_MP_5_of_isDomain`
(`DartLean/Slop/Products/PiDomainFamilyProducts.lean`), shared with `P_160`. -/
@[dart_metaproperty]
theorem not_MP_5_P_161 : ¬ MP_5.{u} P_161 :=
  PiDomainObstruction.not_MP_5_of_isDomain (fun ⟨_, hd, _⟩ => hd)
    PiDomainObstruction.QPowerSeries.{u} P_161_qPowerSeries

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000161`).  Both are **false**, for the single reason that kills every
`commutative_only` DART property at once.

`PROP_000161` ("complete discrete valuation ring") is `commutative_only: true` in DART and is built here via
`SymmetricRingProperty.ofCommRingProperty`, so `P_161.left R` forces `IsMulCommutative R`.  The
witness ring is `PiDomainObstruction.QPowerSeries.{u}` (`(ULift ℚ)⟦X⟧`, a complete DVR by `P_161_qPowerSeries`), which is nontrivial; but `Matrix (Fin 2) (Fin 2) R` is **never**
commutative once `R` is nontrivial (`not_isMulCommutative_matrix_two`: the matrix units satisfy
`E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that ring at `n = 2`, and
`MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita equivalent to
`Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: commutativity is the standard example of a
**non**-Morita-invariant property (Lam, *Lectures on Modules and Rings*, §18), so no property
whose defining condition includes it can be Morita invariant or matrix-stable. -/

/-- **`MP_2` (matrix rings) — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_2_P_161 : ¬ MP_2.{u} P_161 :=
  not_MP_2_of_forces_mulComm (fun h ↦ h.1) (P_161_qPowerSeries.{u})

/-! ### Polynomial rings (`METAPROP_000012`) and power series rings (`METAPROP_000014`) —
**REFUTED**

DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` have no record for `PROP_000161`).  Both are **false**, and the completeness clause never enters: `PROP_000161`
conjoins `IsDiscreteValuationRing`, and neither `R[X]` nor `R⟦X⟧` is a DVR once `R` is a domain
that is not a field (`not_isDiscreteValuationRing_polynomial` /
`not_isDiscreteValuationRing_powerSeries` in `P_160/Meta.lean`: `span {X}` and
`maximalIdeal` are then two distinct nonzero primes).

The witness is the *complete* DVR `(ULift ℚ)⟦t⟧` (`P_161_qPowerSeries`); note that
`(ULift ℚ)⟦t⟧⟦X⟧ = k⟦t, X⟧` *is* a complete Noetherian regular local ring — it just has Krull
dimension `2`, so it is not a discrete valuation ring.  In other words the failure is purely
dimensional, not a completeness failure (Matsumura, *Commutative Ring Theory*, Thm. 15.4;
Bourbaki, *Commutative Algebra* VI §3). -/

/-- **`MP_14` (power series rings) — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_14_P_161 : ¬ MP_14.{u} P_161 := by
  intro h14
  dsimp [MP_14] at h14
  have h := h14 (R := PiDomainObstruction.QPowerSeries.{u}) P_161_qPowerSeries
  obtain ⟨hc, hd, hdvr, hcomp⟩ := h
  exact not_isDiscreteValuationRing_powerSeries PiDomainObstruction.QPowerSeries.{u}
    (IsDiscreteValuationRing.not_isField _) hdvr

end DartLean
