module

public import DartLean.Slop.RingProperties.P_60.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.RingProperties.P_60.Def
public import DartLean.Slop.Rings.R_2.P_generated
public import DartLean.Slop.Framework.LocalStalkEngines

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000060` (characteristic zero field) is not stable under finite (`MP_5`) or
arbitrary (`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅`
a finite product of fields: each factor has characteristic zero but the product has zero
divisors. `QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically: a
`CharZero` field is a field, hence a domain (`IsField.isDomain`), and
`PiDomainObstruction.not_MP_5_of_isDomain` kills every domain-implying property at the
coordinate idempotent of a two-fold product. -/
@[dart_metaproperty]
theorem not_MP_5_P_60.{u} : ¬ MP_5.{u} P_60 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_60)
    (fun h => by obtain ⟨hf, _⟩ := h; exact hf.isDomain) QWitness.{u} P_60_qWitness

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000060`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `IsField` forces `Nontrivial`; the witness is `ULift ℚ`, so the zero
ring fails `P_60` and `MP_7 P_60` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_60 : ¬ MP_7 P_60 :=
  not_MP_7_of_isField (P := P_60) (fun h => h.1) P_60_qWitness

/-! ### `MP_12`/`MP_14` (polynomial / power series rings) — REFUTED.

`PROP_000060` ("characteristic 0 field") is built here via `SymmetricRingProperty.ofFieldProperty`, so
`P_60.left R` forces `IsField R`.  But **neither `R[X]` nor `R⟦X⟧` is ever a field**: `X` is
nonzero yet has constant coefficient `0`, so `X * p = 1` would give `0 = 1` after applying the
(multiplicative) constant-coefficient map.  Any witness ring for `P_60` therefore refutes both
metaproperties outright; the witness reused here is `QWitness.{u}` (`ULift ℚ`), the same one used for the
`MP_1`/`MP_2`/`MP_7` refutations above.

Generic engine: `DartLean/Slop/Framework/FieldPolynomialPowerSeries.lean`
(`not_MP_12_of_isField` / `not_MP_14_of_isField`, resting on Mathlib's `Polynomial.not_isField`
and on `powerSeries_not_isField`, the `[Ring R]`-level strengthening of Mathlib's
`PowerSeries.not_isField`).  Textbook cross-check: `k[X]` is a PID with `dim = 1` and `k⟦X⟧` is a
DVR (Lam, *A First Course in Noncommutative Rings*, §1; Matsumura, *Commutative Ring Theory*,
§8) — both have the nonzero maximal ideal `(X)`, so neither is a field.
-/

end

/-- **`MP_11` (locality) fails for `P_60`**, DART-unrecorded.  `K × K` for
`K = R_2` (`P_60_R_2`) has exactly two stalks, both `≅ K`, but is not a field.  `BooleanWitness`
(stalks `𝔽₂`) cannot be used since `𝔽₂` lacks `P_60`.  Engine: `not_MP_11_of_field_pair_of_isField`
(`LocalStalkEngines.lean`). -/
@[dart_metaproperty]
theorem not_MP_11_P_60 : ¬ MP_11.{u} P_60 :=
  have h := P_60.ulift_iff.{0, u}.mpr P_60_R_2
  not_MP_11_of_field_pair_of_isField h.1 h fun h => h.1

end DartLean
