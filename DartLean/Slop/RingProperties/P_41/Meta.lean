module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesIdempotent

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_41` (Dedekind finite / directly finite)

DART records `MP_3` (subrings), `MP_5`/`MP_6` (finite/arbitrary products, the former via the
generic `MP_5_of_MP_6` bridge), and `MP_10` (center, via the generic `MP_10_of_MP_3` bridge).

`MP_3` is free: Mathlib already has a generic `SubmonoidClass`-level instance
(`Mathlib.Algebra.Group.Submonoid.Defs`, `instance (S : A) [IsDedekindFiniteMonoid M] :
IsDedekindFiniteMonoid S`) that fires directly for `Subring R` since it's a `SubmonoidClass`, so the
proof is `infer_instance`. `MP_6` is the usual pointwise argument (`∀ i, R i`'s multiplication is
componentwise, so `x * y = 1` gives `x i * y i = 1` for each `i`, and Dedekind-finiteness of each
`R i` reverses each of those). -/

/-- **Subrings.** A subring of a Dedekind-finite ring is Dedekind-finite: Mathlib's generic
`SubmonoidClass` instance (`IsDedekindFiniteMonoid S` from `IsDedekindFiniteMonoid M`, for any `S`
in a `SubmonoidClass A M`) already fires for `Subring R`, so this is a bare `infer_instance`. -/
@[dart_metaproperty]
theorem MP_3_P_41 : MP_3 P_41 := by
  dsimp [MP_3, P_41, RingProperty.left]
  intro R _ S h
  infer_instance

/-- **Arbitrary products.** `x * y = 1` in `∀ i, R i` gives `x i * y i = 1` pointwise
(`congrFun`), so each factor's Dedekind-finiteness gives `y i * x i = 1` pointwise, and `funext`
reassembles `y * x = 1`. -/
@[dart_metaproperty]
theorem MP_6_P_41 : MP_6 P_41 := by
  dsimp [MP_6, P_41, RingProperty.left]
  intro ι _ R _ hR
  refine ⟨fun {x y} hxy ↦ funext fun i ↦ ?_⟩
  exact (hR i).mul_eq_one_symm (congrFun hxy i)

@[dart_metaproperty]
theorem MP_5_P_41 : MP_5 P_41 := MP_5_of_MP_6 MP_6_P_41

@[dart_metaproperty]
theorem MP_10_P_41 : MP_10 P_41 := MP_10_of_MP_3 MP_3_P_41

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000041`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_41` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_41 : MP_7 P_41 := by
  dsimp [MP_7, P_41, RingProperty.left]
  intro R _ e he h
  refine ⟨fun {a b} hab ↦ Corner.val_inj he ?_⟩
  have hee : (1 - e) * (1 - e) = 1 - e := by
    rw [sub_mul, one_mul, mul_sub, mul_one, he.eq]; abel
  have ha : a.val * (1 - e) = 0 := by
    rw [mul_sub, mul_one, Corner.coe_mul_e he a, sub_self]
  have hb : (1 - e) * b.val = 0 := by
    rw [sub_mul, one_mul, Corner.e_mul_coe he b, sub_self]
  have hb2 : b.val * (1 - e) = 0 := by
    rw [mul_sub, mul_one, Corner.coe_mul_e he b, sub_self]
  have ha2 : (1 - e) * a.val = 0 := by
    rw [sub_mul, one_mul, Corner.e_mul_coe he a, sub_self]
  have hab' : a.val * b.val = e := congrArg Subtype.val hab
  have key : (a.val + (1 - e)) * (b.val + (1 - e)) = 1 := by
    rw [add_mul, mul_add, mul_add, ha, hb, hab', hee]; abel
  have hrev := h.mul_eq_one_symm key
  have expand : (b.val + (1 - e)) * (a.val + (1 - e)) = b.val * a.val + (1 - e) := by
    rw [add_mul, mul_add, mul_add, hb2, ha2, hee]; abel
  rw [expand] at hrev
  have := congrArg (· - (1 - e)) hrev
  simpa using this

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000041`).

**Peirce padding.**  If `a * b = 1` in `eRe` — i.e. `a.1 * b.1 = e` in `R` — then
`(a.1 + (1 - e)) * (b.1 + (1 - e)) = 1` in `R`, because `a.1 * (1 - e) = 0` and
`(1 - e) * b.1 = 0` (corner elements absorb `e` on both sides) and `(1 - e)² = 1 - e`.  Dedekind
finiteness of `R` reverses that product, and expanding the reversed product the same way leaves
`b.1 * a.1 + (1 - e) = 1`, i.e. `b * a = 1` in `eRe`.  (The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_41 : MP_8 P_41 := MP_8_of_MP_7 MP_7_P_41


/-! ### Localizations (`MP_9`) -/

/-- Every commutative ring is Dedekind finite: `a * b = 1` gives `b * a = 1` by `mul_comm`. -/
theorem P_41_of_isMulCommutative (R : Type*) [Ring R] (hc : IsMulCommutative R) :
    P_41 R := by
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨fun {a b} h => by rwa [mul_comm]⟩

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000041`).  Degenerate but real: the commutative shadow of "Dedekind finite"
is "all commutative rings", and `MP_9` only ever evaluates a property on commutative rings. -/
@[dart_metaproperty]
theorem MP_9_P_41 : MP_9 P_41 := MP_9_of_forall_isMulCommutative P_41 P_41_of_isMulCommutative

/-! ### `MP_11`, `MP_15` — free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated
algebras) each conclude the property for a **commutative** ring, so a property enjoyed by *every*
commutative ring gets both for free, with the hypothesis entirely unused.  Since
Dedekind-finiteness holds for every commutative ring (P_41_of_isMulCommutative), this closes
both DART-unrecorded pairs at once.  (`MP_13` is **false**: the noncommutative `I`-adic
completion is not commutative; see `not_MP_13_P_41` in `MetaRefutations.lean`.) -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000041`).  Degenerate, exactly as `MP_9_P_41`/`MP_10_P_41`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_41 : MP_11 P_41 :=
  MP_11_of_forall_isMulCommutative P_41 P_41_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000041`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_41 : MP_15 P_41 :=
  MP_15_of_forall_isMulCommutative P_41 P_41_of_isMulCommutative


/-! ### Polynomial and power series rings (`MP_12`/`MP_14`) — **both true**

DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` have no record for `PROP_000041`).

The idempotent engine of `DartLean/Slop/Polynomial/PolynomialPowerSeriesIdempotent.lean` again.  If `f * g = 1`
in `R[X]` then `h := g * f` is idempotent (`h * h = g * (f * g) * f = h`) and its constant
coefficient is `g₀ * f₀`, which is `1` because `f₀ * g₀ = 1` and `R` is Dedekind finite.  An
idempotent with constant coefficient `1` is `1`, so `g * f = 1`.  Verbatim the same for `R⟦X⟧`. -/

/-- **Polynomial rings.**  DART-unrecorded (`METAPROP_000012` has no record for `PROP_000041`). -/
@[dart_metaproperty]
theorem MP_12_P_41 : MP_12 P_41 := by
  dsimp [MP_12, P_41]
  intro R _ h
  have := h
  refine ⟨fun {f g} hfg => ?_⟩
  have hidem : IsIdempotentElem (g * f) := by
    change g * f * (g * f) = g * f
    rw [mul_assoc, ← mul_assoc f g f, hfg, one_mul]
  refine polynomial_eq_one_of_isIdempotentElem hidem ?_
  have h0 : f.coeff 0 * g.coeff 0 = 1 := by
    have := congrArg (Polynomial.constantCoeff (R := R)) hfg
    simpa using this
  simpa [Polynomial.mul_coeff_zero] using mul_eq_one_symm h0

/-- **Power series rings.**  DART-unrecorded (`METAPROP_000014` has no record for `PROP_000041`). -/
@[dart_metaproperty]
theorem MP_14_P_41 : MP_14 P_41 := by
  dsimp [MP_14, P_41]
  intro R _ h
  have := h
  refine ⟨fun {f g} hfg => ?_⟩
  have hidem : IsIdempotentElem (g * f) := by
    change g * f * (g * f) = g * f
    rw [mul_assoc, ← mul_assoc f g f, hfg, one_mul]
  refine powerSeries_eq_one_of_isIdempotentElem hidem ?_
  have h0 : PowerSeries.constantCoeff f * PowerSeries.constantCoeff g = 1 := by
    have := congrArg (PowerSeries.constantCoeff (R := R)) hfg
    simpa using this
  simpa using mul_eq_one_symm h0

end DartLean
