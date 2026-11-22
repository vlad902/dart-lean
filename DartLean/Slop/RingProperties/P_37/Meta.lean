module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.Matrix.Corner
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesIdempotent
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_37` (strongly connected: only trivial idempotents)

DART records `PROP_000037` as having the metaproperties: subrings (`MP_3`), the corner `eRe` for an
*arbitrary* idempotent (`MP_7`, strictly stronger than the recorded full-idempotent `MP_8`, which is
then a free specialization via `MP_8_of_MP_7`), and the center (`MP_10`, a free specialization of
`MP_3` via `MP_10_of_MP_3`). -/

/-- **Subrings.** An idempotent of a subring `S ≤ R` is, via `S.subtype`, an idempotent of `R`
(`IsIdempotentElem.map`); strong connectedness of `R` forces it to `0`/`1` in `R`, and `S.subtype`
is injective, so it was already `0`/`1` in `S`. -/
@[dart_metaproperty]
theorem MP_3_P_37 : MP_3 P_37 := by
  dsimp [MP_3, P_37]
  intro R _ S h s hs
  rcases h (s : R) (hs.map S.subtype) with h0 | h1
  · exact .inl (Subtype.ext (by simpa using h0))
  · exact .inr (Subtype.ext (by simpa using h1))

/-- **The corner `eRe` for an arbitrary idempotent.** An idempotent `f` of `eRe` is (via
`Subtype.val`, definitionally multiplicative on the corner) an idempotent of `R`, so strong
connectedness of `R` forces `f.1 = 0` or `f.1 = 1`. The `f.1 = 0` case gives `f = 0` directly. The
`f.1 = 1` case is the interesting one: from `f.1 ∈ eRe` we get `e * f.1 = f.1`
(`Corner.mul_val`), and substituting `f.1 = 1` forces `e = 1` — so the corner's own identity
`(1 : he.Corner).1 = e` in fact equals `f.1`, giving `f = 1`.

DART records only `METAPROP_000008` (the full-idempotent case) for `PROP_000037`; this is the
stronger, unconditional statement. -/
@[dart_metaproperty]
theorem MP_7_P_37 : MP_7 P_37 := by
  dsimp [MP_7, P_37]
  intro R _ e idem h f hf
  have hf1 : IsIdempotentElem f.val := congrArg Subtype.val hf.eq
  rcases h f.val hf1 with h0 | h1
  · exact .inl (Subtype.ext h0)
  · have he1 : e = 1 := by
      have hmul := Corner.mul_val idem f
      rwa [h1, mul_one] at hmul
    exact .inr (Subtype.ext (h1.trans he1.symm))

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_37` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_37 : MP_8 P_37 := MP_8_of_MP_7 MP_7_P_37

/-- **The center.** A free specialization of `MP_3_P_37` via the generic `MP_10_of_MP_3` bridge. -/
@[dart_metaproperty]
theorem MP_10_P_37 : MP_10 P_37 := MP_10_of_MP_3 MP_3_P_37

/-! ### Polynomial and power series rings (`MP_12`/`MP_14`) — **both true**

DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` have no record for `PROP_000037`).

Both cells run on the same one-line engine, `DartLean/Slop/Polynomial/PolynomialPowerSeriesIdempotent.lean`:
an idempotent of `R[X]` (resp. `R⟦X⟧`) whose constant coefficient is `0` is itself `0`.  Since
`constantCoeff` is a ring hom, the constant coefficient of an idempotent is an idempotent of `R`,
hence `0` or `1` by strong connectedness; the engine then pins the whole (power) series.

Note the *stronger* folklore-sounding statement "every idempotent of `R[X]` is constant" is **false**
for noncommutative `R` — `!![1, X; 0, 0]` is a non-constant idempotent of `M₂(k[X])` — so the
argument really has to go through the fibre over `0` rather than through a constancy claim. -/

/-- **Polynomial rings.**  DART-unrecorded (`METAPROP_000012` has no record for `PROP_000037`). -/
@[dart_metaproperty]
theorem MP_12_P_37 : MP_12 P_37 := by
  dsimp [MP_12, P_37]
  intro R _ h f hf
  exact polynomial_eq_zero_or_one_of_isIdempotentElem hf
    (h _ (hf.map (Polynomial.constantCoeff (R := R))))

/-- **Power series rings.**  DART-unrecorded (`METAPROP_000014` has no record for `PROP_000037`). -/
@[dart_metaproperty]
theorem MP_14_P_37 : MP_14 P_37 := by
  dsimp [MP_14, P_37]
  intro R _ h f hf
  exact powerSeries_eq_zero_or_one_of_isIdempotentElem hf
    (h _ (hf.map (PowerSeries.constantCoeff (R := R))))

end DartLean
