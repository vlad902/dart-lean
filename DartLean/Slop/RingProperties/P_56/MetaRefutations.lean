module

public import DartLean.Slop.RingProperties.P_56.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.Framework.MP15RuleI_A
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.RingProperties.P_56.Def
public import DartLean.Slop.Rings.R_3.Properties
public import DartLean.Slop.Framework.FieldPolynomialPowerSeries
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000056` (Euclidean field) is not stable under finite (`MP_5`) or arbitrary
(`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite
product of fields: each factor could be a Euclidean field but the product has zero divisors.
`RWitness × RWitness` (`ULift ℝ` squared) is the same argument, universe-polymorphically: a
Euclidean field is a field, hence a domain (`IsField.isDomain`), and
`PiDomainObstruction.not_MP_5_of_isDomain` kills every domain-implying property at the
coordinate idempotent of a two-fold product. (`ℚ` is not Euclidean — `2` has no square root —
so `QWitness` cannot serve here; `RWitness` from `P_56/Meta.lean` is used instead.) -/
@[dart_metaproperty]
theorem not_MP_5_P_56.{u} : ¬ MP_5.{u} P_56 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_56)
    (fun h => by obtain ⟨hf, _⟩ := h; exact hf.isDomain) RWitness.{u} P_56_rWitness

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000056`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `IsField` forces `Nontrivial`; the witness is `ULift ℝ`, so the zero
ring fails `P_56` and `MP_7 P_56` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_56 : ¬ MP_7 P_56 :=
  not_MP_7_of_isField (P := P_56) (fun h => h.1) P_56_rWitness

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000056`).  Both are **false**, for the single reason that kills every `commutative_only`
DART property at once.

`PROP_000056` ("Euclidean field") is `commutative_only: true` in DART and is built here via `SymmetricRingProperty.ofFieldProperty`,
so `P_56.left R` forces `IsField R`, in particular commutativity.  The witness is `RWitness.{u}` (`ULift ℝ`), which is nontrivial; but
`Matrix (Fin 2) (Fin 2) RWitness.{u}` is **never** commutative (`not_isMulCommutative_matrix_two`: the
matrix units satisfy `E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that
ring at `n = 2`, and `MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita
equivalent to `Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: a Morita-invariant or matrix-stable property is
by definition insensitive to passing to `Mₙ(R)`, and no property whose defining condition includes
commutativity can be (Lam, *Lectures on Modules and Rings*, §18: commutativity is the standard
example of a **non**-Morita-invariant property). -/

/-- **`MP_2` (matrix rings) — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_2_P_56 : ¬ MP_2.{u} P_56 := not_MP_2_of_isField (fun h ↦ h.1) P_56_rWitness

/-! ### `MP_12`/`MP_14` (polynomial / power series rings) — REFUTED.

`PROP_000056` ("Euclidean field") is built here via `SymmetricRingProperty.ofFieldProperty`, so
`P_56.left R` forces `IsField R`.  But **neither `R[X]` nor `R⟦X⟧` is ever a field**: `X` is
nonzero yet has constant coefficient `0`, so `X * p = 1` would give `0 = 1` after applying the
(multiplicative) constant-coefficient map.  Any witness ring for `P_56` therefore refutes both
metaproperties outright; the witness reused here is `RWitness.{u}` (`ULift ℝ`), the same one used for the
`MP_1`/`MP_2`/`MP_7` refutations above.

Generic engine: `DartLean/Slop/Framework/FieldPolynomialPowerSeries.lean`
(`not_MP_12_of_isField` / `not_MP_14_of_isField`, resting on Mathlib's `Polynomial.not_isField`
and on `powerSeries_not_isField`, the `[Ring R]`-level strengthening of Mathlib's
`PowerSeries.not_isField`).  Textbook cross-check: `k[X]` is a PID with `dim = 1` and `k⟦X⟧` is a
DVR (Lam, *A First Course in Noncommutative Rings*, §1; Matsumura, *Commutative Ring Theory*,
§8) — both have the nonzero maximal ideal `(X)`, so neither is a field.
-/

end

/-- `PROP_000056` does not satisfy `METAPROP_000015` (finite-type commutative algebras) —
Rule I: `P_56` forces `IsField`, so the same field witness that refutes `MP_12`
(`P_56_rWitness`) refutes `MP_15` too (`not_MP_15_of_isField`, mirroring
`not_MP_12_of_isField`): the witness field's polynomial ring is a finite-type algebra that is
never a field. -/
@[dart_metaproperty]
theorem not_MP_15_P_56 : ¬ MP_15.{u} P_56 :=
  not_MP_15_of_isField (fun h ↦ h.1) P_56_rWitness

/-- **`MP_11` (locality) fails for `P_56`**, DART-unrecorded.  `K × K` for
`K = R_3` (`P_56_R_3`) has exactly two stalks, both `≅ K`, but is not a field.  `BooleanWitness`
(stalks `𝔽₂`) cannot be used since `𝔽₂` lacks `P_56`.  Engine: `not_MP_11_of_field_pair_of_isField`
(`LocalStalkEngines.lean`). -/
@[dart_metaproperty]
theorem not_MP_11_P_56 : ¬ MP_11.{u} P_56 :=
  have h := P_56.ulift_iff.{0, u}.mpr P_56_R_3
  not_MP_11_of_field_pair_of_isField h.1 h fun h => h.1

end DartLean
