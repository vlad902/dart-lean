module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.RingProperties.P_144.Meta

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_40` (Abelian: every idempotent is central)

DART records `MP_3` (subrings), `MP_5`/`MP_6` (finite/arbitrary products, `MP_5` via the generic
`MP_5_of_MP_6` bridge), `MP_10` (center, via the generic `MP_10_of_MP_3` bridge), and `MP_12`
(polynomial rings `R[X]`). -/

/-- **Arbitrary products.** `∀ i, R i`'s ring operations are pointwise, so an idempotent `e` of
the product is idempotent in each factor (`congrFun`), each factor's abelian-ness makes `e i`
central in `R i`, and `funext` reassembles centrality of `e` in the product. -/
@[dart_metaproperty]
theorem MP_6_P_40 : MP_6 P_40 := by
  dsimp [MP_6, P_40, RingProperty.left]
  intro ι _ R _ hR e he x
  funext i
  exact hR i (e i) (congrFun he i) (x i)

/-- **Subrings.** If `S : Subring R` and `e : S` is idempotent, it's idempotent in `R` too (via
the subring inclusion, a `MulHomClass` map), so `R`'s abelian-ness makes `(e : R)` central in `R`
— in particular commuting with `(x : R)` for `x : S`. Transport that equation back into `S` via
`Subtype.ext`; `Subring.coe_mul` matches it against `e * x = x * e` in `S`. -/
@[dart_metaproperty]
theorem MP_3_P_40 : MP_3 P_40 := by
  dsimp [MP_3, P_40, RingProperty.left]
  intro R _ S hR e he x
  refine Subtype.ext ?_
  simpa using hR (e : R) (he.map S.subtype) (x : R)

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000040`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8` is a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_40 : MP_7 P_40 := by
  dsimp [MP_7, P_40, RingProperty.left]
  intro R _ e he h f hf x
  exact Corner.val_inj he (h f.val (congrArg Subtype.val hf) x.val)

/-! ### Localizations (`MP_9`) -/

/-- Every commutative ring is Abelian: *every* element is central, idempotent or not. -/
theorem P_40_of_isMulCommutative (R : Type*) [Ring R] (hc : IsMulCommutative R) :
    P_40 R := by
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact fun e _ x => mul_comm e x

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000040`).

Degenerate but real, exactly as for `P_36`: `MP_9` only ever evaluates a property on
*commutative* rings, and there every idempotent is trivially central, so the hypothesis on `R`
is not used.  This is the extreme case of the "commutative shadow" test — the shadow of
"Abelian" is "all commutative rings". -/
@[dart_metaproperty]
theorem MP_9_P_40 : MP_9 P_40 := MP_9_of_forall_isMulCommutative P_40 P_40_of_isMulCommutative

/-! ### `MP_11`, `MP_15` — free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated
algebras) each conclude the property for a **commutative** ring, so a property enjoyed by *every*
commutative ring gets both for free, with the hypothesis entirely unused.  Since
the property (abelian: all idempotents central) holds for every commutative ring (P_40_of_isMulCommutative), this closes
both DART-unrecorded pairs at once.  (`MP_13` is **false**: the noncommutative `I`-adic
completion is not commutative; see `not_MP_13_P_40` in `MetaRefutations.lean`.) -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000040`).  Degenerate, exactly as `MP_9_P_40`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_40 : MP_11 P_40 :=
  MP_11_of_forall_isMulCommutative P_40 P_40_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000040`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_40 : MP_15 P_40 :=
  MP_15_of_forall_isMulCommutative P_40 P_40_of_isMulCommutative


/-! ## Power series rings (`MP_14`) — **TRUE**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000040`).  (`METAPROP_000012` is DART-recorded **true**; this is the power-series companion.)

Over an abelian ring the idempotents of `R⟦X⟧` are not merely central, they are exactly the
**constant** ones.  The polynomial-ring degree argument behind `MP_12` cannot be
reused verbatim, but the power-series side has a cleaner mechanism, already
built for `P_144`: every idempotent `f` of `R⟦X⟧` is *conjugate by a unit* to the constant
idempotent `C (constantCoeff f)` (`PowerSeriesCompressible.exists_conj_constant`, the unit being
`w = f·C c + (1-f)(1-C c)`, whose constant coefficient is `1`).  If `R` is abelian then
`c := constantCoeff f` is a central idempotent of `R`, so `C c` is central in `R⟦X⟧`
(centrality of a power series is checked coefficientwise), and the conjugation collapses:
`f = w (C c) w⁻¹ = (C c) w w⁻¹ = C c`.  Hence `f` is itself central.

The same statement fails badly one step up the "abelian" ladder: idempotents of `R⟦X⟧` for a
non-abelian `R` need *not* be constant (`!![1,X;0,0] ∈ M₂(k⟦X⟧)`), which is why the argument has
to go through the fibre over the constant coefficient rather than a constancy claim. -/

open PowerSeries in
/-- **Power series rings over an abelian ring are abelian.** -/
@[dart_metaproperty]
theorem MP_14_P_40 : MP_14 P_40 := by
  dsimp [MP_14, P_40, RingProperty.left]
  intro R _ h f hf
  have hce : IsIdempotentElem (constantCoeff f) := hf.map (constantCoeff (R := R))
  have hcen : ∀ y : R⟦X⟧, (C (constantCoeff f) : R⟦X⟧) * y = y * C (constantCoeff f) := by
    intro y
    refine PowerSeriesCompressible.mul_comm_of_coeff_comm ?_
    intro i j
    rcases eq_or_ne i 0 with rfl | hi
    · simpa using h _ hce (coeff j y)
    · simp [PowerSeries.coeff_C, hi]
  obtain ⟨u, hu⟩ := PowerSeriesCompressible.exists_conj_constant hf
  have hfc : f = (C (constantCoeff f) : R⟦X⟧) := by
    nth_rewrite 1 [hu]
    rw [PowerSeriesCompressible.conjEquiv_apply, ← hcen (u : R⟦X⟧), mul_assoc,
      Units.mul_inv, mul_one]
  intro x
  rw [hfc]
  exact hcen x

end DartLean
