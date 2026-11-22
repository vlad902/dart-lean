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

@[dart_metaproperty]
theorem MP_5_P_40 : MP_5 P_40 := MP_5_of_MP_6 MP_6_P_40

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

@[dart_metaproperty]
theorem MP_10_P_40 : MP_10 P_40 := MP_10_of_MP_3 MP_3_P_40

open Polynomial in
/-- Every idempotent of `R[X]`, for `R` abelian, is the constant polynomial on an idempotent of
`R`. -/
theorem isIdempotentElem_polynomial_eq_C (R : Type*) [Ring R]
    (hR : ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e)
    (p : R[X]) (hp : IsIdempotentElem p) : p = C (p.coeff 0) := by
  set e0 := p.coeff 0 with he0
  have hidem0 : IsIdempotentElem e0 := by
    rw [he0, IsIdempotentElem]
    have := congrArg (fun q => q.coeff 0) hp.eq
    simpa [Polynomial.mul_coeff_zero] using this
  have hzero : ∀ n, 1 ≤ n → p.coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      have hcoeff : ∑ x ∈ Finset.antidiagonal (m + 1), p.coeff x.1 * p.coeff x.2 = p.coeff (m + 1) := by
        have := congrArg (fun q => q.coeff (m + 1)) hp.eq
        simpa [Polynomial.coeff_mul] using this
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * p.coeff j),
        Finset.sum_range_succ', Finset.sum_range_succ] at hcoeff
      have hmid : ∑ x ∈ Finset.range m, p.coeff (x + 1) * p.coeff (m + 1 - (x + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_range] at hx
        rw [ih (x + 1) (by omega) (by omega), zero_mul]
      rw [hmid, Nat.sub_self, Nat.sub_zero, zero_add] at hcoeff
      -- hcoeff : p.coeff (m + 1) * p.coeff 0 + p.coeff 0 * p.coeff (m + 1) = p.coeff (m + 1)
      set b := p.coeff (m + 1) with hb
      have hcomm : e0 * b = b * e0 := hR e0 hidem0 b
      rw [← hcomm] at hcoeff
      -- hcoeff : e0 * b + e0 * b = b
      have h3 : e0 * (e0 * b + e0 * b) = e0 * b := by rw [hcoeff]
      rw [mul_add, ← mul_assoc, hidem0.eq] at h3
      -- h3 : e0 * b + e0 * b = e0 * b
      have hab : e0 * b = 0 := add_left_cancel (a := e0 * b) (by rw [add_zero]; exact h3)
      rw [hab, add_zero] at hcoeff
      exact hcoeff.symm
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [he0]
  · rw [hzero n (Nat.one_le_iff_ne_zero.mpr hn), Polynomial.coeff_C]
    simp [hn]

open Polynomial in
/-- **Polynomial rings.** Every idempotent `p` of `R[X]` equals `C (p.coeff 0)` for an idempotent
`p.coeff 0` of `R` (`isIdempotentElem_polynomial_eq_C`) — this step genuinely uses `R`'s
abelian-ness (not just commutativity of `R`, which `R` need not have): the coefficient-`1` argument
in that lemma's induction relies on the centrality of `p.coeff 0` to commute `p.coeff i * p.coeff 0`
past `p.coeff 0 * p.coeff i`, not on any commutativity of the other coefficients with each other.
Once `p = C e0`, `e0`'s centrality in `R` gives centrality of `C e0` in `R[X]` directly:
`R[X]`'s multiplication scales coefficients on one side only (`coeff_C_mul`/`coeff_mul_C`, true for
any, even noncommutative, semiring), so `(C e0 * q).coeff n = e0 * q.coeff n` and
`(q * C e0).coeff n = q.coeff n * e0` agree by `e0`'s centrality (`hR`) applied to `q.coeff n`. -/
@[dart_metaproperty]
theorem MP_12_P_40 : MP_12 P_40 := by
  dsimp [MP_12, P_40, RingProperty.left]
  intro R _ hR p hp q
  have hpC := isIdempotentElem_polynomial_eq_C R hR p hp
  have hidem0 : IsIdempotentElem (p.coeff 0) := by
    have h0 := congrArg (fun r => r.coeff 0) hp.eq
    simpa [Polynomial.mul_coeff_zero, IsIdempotentElem] using h0
  rw [hpC]
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
  exact hR (p.coeff 0) hidem0 (q.coeff n)

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000040`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_40` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_40 : MP_7 P_40 := by
  dsimp [MP_7, P_40, RingProperty.left]
  intro R _ e he h f hf x
  exact Corner.val_inj he (h f.val (congrArg Subtype.val hf) x.val)

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000040`).

An idempotent of `eRe` is an idempotent of `R` (the corner's multiplication *is* `R`'s), so it is
central in `R` by hypothesis and a fortiori commutes with every element of `eRe ⊆ R`.  (The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_40 : MP_8 P_40 := MP_8_of_MP_7 MP_7_P_40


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
for `PROP_000040`).  Degenerate, exactly as `MP_9_P_40`/`MP_10_P_40`:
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
**constant** ones.  The `MP_12` proof above (`isIdempotentElem_polynomial_eq_C`) cannot be reused
verbatim — it is a degree argument — but the power-series side has a cleaner mechanism, already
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
