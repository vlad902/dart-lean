module

public import DartLean.Slop.RingProperties.P_113.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.RingProperties.P_113.Def
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Divisibility.FieldDomainProperties
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import DartLean.Slop.Rings.R_1.ULift
public import Mathlib.Data.EReal.Inv
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000113` (Euclidean domain) is not stable under finite (`MP_5`) or arbitrary
(`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite
product of fields: each factor is a Euclidean domain but the product has zero divisors.
`QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically: an
`IsEuclideanDomain` witness transfers to Mathlib's bundled `EuclideanDomain`, which is a
domain. -/
@[dart_metaproperty]
theorem not_MP_5_P_113.{u} : ¬ MP_5.{u} P_113 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_113)
    (fun h => by
      obtain ⟨hcomm, hne⟩ := h
      let := @IsMulCommutative.instCommRing _ _ hcomm
      obtain ⟨inst, -⟩ := hne
      let := inst.toEuclideanDomain
      exact inferInstance)
    QWitness.{u} P_113_qWitness

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000113`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `IsEuclideanDomain` carries a `nontrivial` field, so the zero
ring fails `P_113` and `MP_7 P_113` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_113 : ¬ MP_7 P_113 :=
  not_MP_7_of_requires_nontrivial (P := P_113)
    (fun h => h.2.choose.nontrivial) P_113_qWitness

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000113`).  Both are **false**, for the single reason that kills every `commutative_only`
DART property at once.

`PROP_000113` ("Euclidean domain") is `commutative_only: true` in DART and is built here via `SymmetricRingProperty.ofCommRingProperty`,
so `P_113.left R` forces `IsMulCommutative R`.  The witness is `QWitness.{u}` (`ULift ℚ`, a Euclidean domain), which is nontrivial; but
`Matrix (Fin 2) (Fin 2) QWitness.{u}` is **never** commutative (`not_isMulCommutative_matrix_two`: the
matrix units satisfy `E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that
ring at `n = 2`, and `MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita
equivalent to `Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: a Morita-invariant or matrix-stable property is
by definition insensitive to passing to `Mₙ(R)`, and no property whose defining condition includes
commutativity can be (Lam, *Lectures on Modules and Rings*, §18: commutativity is the standard
example of a **non**-Morita-invariant property). -/

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000113`).

**`MP_14 P_113` is false**, and the witness is the most familiar Euclidean domain of all: `ℤ`.
A Euclidean domain is a principal ideal ring, but `ℤ⟦X⟧` is two-dimensional and its finitely
generated ideal `(2, X)` is not principal (`not_isPrincipal_span_pair_powerSeries`,
`DartLean/Slop/PowerSeries/PowerSeriesPrincipal.lean`) — the exact power-series analogue of the classical
"`(2, X) ⊆ ℤ[X]` is not principal".

**A field is not a witness** (the standing warning of this family): `k⟦X⟧` is a DVR,
which *is* Euclidean (the `X`-order is a Euclidean function), so the failure genuinely needs a base
ring of Krull dimension `≥ 1`.  Same mechanism as `not_MP_14_P_111` (Dedekind) and
`not_MP_14_P_112` (Prüfer): `dim R⟦X⟧ = dim R + 1` for Noetherian `R` (Matsumura, *Commutative
Ring Theory*, Thm. 15.4). -/

/-- **`ℤ` is a Euclidean domain** in the `P_113` packaging, transported to `Type u` along
`ULift.ringEquiv`. -/
theorem P_113_intWitness : P_113.left IntWitness.{u} := by
  let : EuclideanDomain IntWitness.{u} :=
    (ULift.ringEquiv : IntWitness.{u} ≃+* ℤ).euclideanDomain
  exact P_113.of_euclideanDomain _ (fun x => (ULift.ringEquiv x : ℤ).natAbs) fun _ _ h => h

/-- `(2 : ULift ℤ)` is a nonzero nonunit. -/
theorem two_ne_zero_intWitness : (2 : IntWitness.{u}) ≠ 0 := by
  intro h
  have := congrArg (ULift.ringEquiv : IntWitness.{u} ≃+* ℤ) h
  simp at this

theorem not_isUnit_two_intWitness : ¬ IsUnit (2 : IntWitness.{u}) := by
  intro h
  have h2 : IsUnit ((ULift.ringEquiv : IntWitness.{u} ≃+* ℤ) 2) :=
    h.map (ULift.ringEquiv : IntWitness.{u} ≃+* ℤ)
  rw [map_ofNat] at h2
  rcases Int.isUnit_iff.mp h2 with h3 | h3 <;> omega

/-- **Power series rings — REFUTED.**  `ℤ⟦X⟧` is not even a principal ideal ring. -/
@[dart_metaproperty]
theorem not_MP_14_P_113 : ¬ MP_14.{u} P_113 := by
  intro h
  obtain ⟨_, hed, -⟩ := h (R := IntWitness.{u}) P_113_intWitness
  have hpir : IsPrincipalIdealRing (PowerSeries IntWitness.{u}) := by
    let := hed.toEuclideanDomain
    infer_instance
  exact not_isPrincipal_span_pair_powerSeries (S := IntWitness.{u})
    two_ne_zero_intWitness not_isUnit_two_intWitness (hpir.principal _)

end

/-- `P_113` (Euclidean domain) forces the ring to be a domain. -/
theorem isDomain_of_P_113 {R : Type*} [Ring R] (h : P_113.left R) : IsDomain R := by
  obtain ⟨_, h, -⟩ := h
  let : CommRing R := IsMulCommutative.instCommRing
  let := h.toEuclideanDomain
  infer_instance

/-- **`MP_11` ("is local") is FALSE for `P_113` (Euclidean domain).**  DART-unrecorded.  Every stalk of the
Boolean ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is a field, which has `P_113` (`P_113_of_field`), but
`∏_ℕ 𝔽₂` is not a domain (`not_MP_11_of_forces_isDomain`). -/
@[dart_metaproperty]
theorem not_MP_11_P_113.{u} : ¬ MP_11.{u} P_113 :=
  not_MP_11_of_forces_isDomain (fun h => isDomain_of_P_113 h) P_113_of_field

end DartLean
