module

public import DartLean.Slop.RingProperties.P_169.Meta
public import DartLean.Slop.RingProperties.P_169.Def
public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import DartLean.Slop.RingProperties.P_174.Meta
public import Mathlib.MeasureTheory.Covering.Besicovitch

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000169` (almost maximal domain) is not stable under finite (`MP_5`) or
arbitrary (`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅`
a finite product of fields: each factor is an almost maximal domain but the product has zero
divisors. `QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_169.{u} : ¬ MP_5.{u} P_169 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_169)
    (fun h => by obtain ⟨_, hp⟩ := h; exact hp.1) QWitness.{u} P_169_qWitness

open LocNonLocal in
/-- DaRT-unrecorded: `PROP_000169` does not satisfy `METAPROP_000009` (localization).
`R₃ = k⟦x⟧⟦y⟧⟦z⟧` has `P_169` (`T_100009`); `T₃ = R₃[1/(x+y)]` has the nonzero ideal `ker(z ↦ 0)`
with quotient `k⟦x⟧⟦y⟧[1/(x+y)]`, a non-local domain, hence not linearly compact
(`not_P_174_nlWitness3`).
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_169.{u} : ¬ MP_9.{u} P_169 := by
  intro h
  obtain ⟨_, _, h174⟩ := h (Submonoid.powers nlS3) (P_169_base NLBase3)
  exact not_P_174_nlWitness3 h174

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000169`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsDomain` conjunct,
so the zero
ring fails `P_169` and `MP_7 P_169` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_169 : ¬ MP_7 P_169 :=
  not_MP_7_of_requires_nontrivial (P := P_169)
    (fun h => haveI := h.2.1; inferInstance) P_169_qWitness

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000169`).  Both are **false**, for the single reason that kills every
`commutative_only` DART property at once.

`PROP_000169` ("almost maximal domain") is `commutative_only: true` in DART and is built here via
`SymmetricRingProperty.ofCommRingProperty`, so `P_169.left R` forces `IsMulCommutative R`.  The
witness ring is `QWitness.{u}` (`ULift ℚ`, a field, hence an almost maximal domain by
`P_169_qWitness`), which is nontrivial; but `Matrix (Fin 2) (Fin 2) R` is **never**
commutative once `R` is nontrivial (`not_isMulCommutative_matrix_two`: the matrix units satisfy
`E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that ring at `n = 2`, and
`MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita equivalent to
`Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: commutativity is the standard example of a
**non**-Morita-invariant property (Lam, *Lectures on Modules and Rings*, §18), so no property
whose defining condition includes it can be Morita invariant or matrix-stable. -/

/-! ### Polynomial rings (`METAPROP_000012`) and power series rings (`METAPROP_000014`) —
**REFUTED**

DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` have no record for `PROP_000169`).  Both are **false**, inherited verbatim from `PROP_000174`: `P_169` is
`IsDomain ∧ P_174`, the domain conjunct survives both extensions, and the almost-maximal conjunct
does not, because

> `R[X] ⧸ (X) ≅ R` and `R⟦X⟧ ⧸ (X) ≅ R` with `(X) ≠ 0`, so `P_174 R[X] → P_171 R`.

The witness is again `ℤ`, an almost maximal *domain* (`P_169_intWitness`) that is not linearly
compact (`not_P_170_intWitness`).  Brandal, *Almost maximal integral domains and finitely
generated modules*, Trans. AMS **183** (1973) 203–222, Thm. 2.9 (a domain is almost maximal iff it
is `h`-local and locally almost maximal) — note that `ℤ[X]` also fails the `h`-local half, which
is the `P_166` refutation; either conjunct alone kills the cell. -/

/-- **`ℤ` is an almost maximal domain.**  Domain plus `P_174_intWitness`. -/
theorem P_169_intWitness : P_169.left IntWitness.{u} :=
  ⟨inferInstance, inferInstance, P_174_intWitness⟩

/-- **`MP_14` (power series rings) — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_14_P_169 : ¬ MP_14.{u} P_169 := by
  intro h14
  dsimp [MP_14] at h14
  obtain ⟨hcomm, hdom, h174⟩ := h14 (R := IntWitness.{u}) P_169_intWitness
  exact not_P_174_powerSeries_intWitness h174

end

/-- **`MP_11` ("is local") is FALSE for `P_169`.** DaRT-unrecorded. Boolean-witness engine
(`not_MP_11_of_boolean_witness`): every stalk of `BooleanWitness` is a field, and every field has
`P_169` (`P_169_of_isField`), but `∏_ℕ 𝔽₂` is not a domain. -/
@[dart_metaproperty]
theorem not_MP_11_P_169.{u} : ¬ MP_11.{u} P_169 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean (fun hK => P_169_of_isField hK)
    fun ⟨_, hdom, _⟩ => not_isDomain_booleanWitness hdom

end DartLean
