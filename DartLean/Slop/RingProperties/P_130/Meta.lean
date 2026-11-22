module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_130.Def
public import DartLean.Slop.CommutativeAlgebra.KrullPowerSeries
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_130` ("Krull domain")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000130`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000130`).

**A localization `S⁻¹R` of a Krull domain at any submonoid `S` with `0 ∉ S` is again a Krull
domain**: Matsumura, *Commutative Ring Theory*, Thm. 12.1; Bourbaki, *Commutative Algebra*,
Ch. VII §1 no. 4, Prop. 6; Fossum, *The Divisor Class Group of a Krull Domain*, Prop. 1.4.

`P_130` is the hand-rolled three-clause
`IsKrullDomainPred` (see `Def.lean`) and all three clauses are re-proved for `Localization S` in
`DartLean/Slop/RingProperties/P_130/KrullLocalization.lean`; see
`KrullLoc.isKrullDomainPred_localization`.  The three ingredients developed there are

* `KrullLoc.height_comap_of_isLocalization` — contraction along `R → S⁻¹R` preserves
  `Ideal.height` (the primes of `S⁻¹R` correspond to the primes of `R` disjoint from `S`, and
  that subset of `Spec R` is downward closed, so `Order.height_eq_of_strictMono` applies);
* `KrullLoc.exists_dvd_pow_of_not_isUnit` / `KrullLoc.exists_pow_mul_eq_of_mem` — the only
  valuation theory needed, in divisibility form: in a DVR a nonzero `b` divides a power of every
  non-unit;
* `KrullLoc.exists_mem_of_forall_disjoint` — the hard intersection clause: if `x ∈ Frac R` lies
  in `R_P` for every height-one `P` disjoint from `S`, then `s·x ∈ R` for a suitable `s ∈ S`
  (Matsumura's clearing-denominators argument, with `s := ∏ t_P ^ n_P` over the finitely many
  height-one primes containing the denominator of `x` and meeting `S`).

`MP_9`'s `Nontrivial (Localization S)` side condition is exactly the `0 ∉ S` this needs. -/
@[dart_metaproperty]
theorem MP_9_P_130 : MP_9 P_130 := by
  dsimp [MP_9, P_130, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, hdom, hkrull⟩ := h
  have hS : (0 : R) ∉ S := zero_notMem_of_nontrivial_localization S
  have hle : S ≤ nonZeroDivisors R := le_nonZeroDivisors_of_nontrivial_localization S
  have hdomT : IsDomain (Localization S) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  exact ⟨inferInstance, hdomT, KrullLoc.isKrullDomainPred_localization S hS hkrull⟩

/-- **Polynomial rings.**  DART-unrecorded (`METAPROP_000012` has no record for `PROP_000130`): a *suggestion* for DART rather than a correction of it.

**`A[X]` is a Krull domain whenever `A` is**: Matsumura, *Commutative Ring Theory*, Thm. 12.4(iii);
Bourbaki, *Commutative Algebra* Ch. VII §1 no. 9 Prop. 13; Fossum, *The Divisor Class Group of a
Krull Domain*, Prop. 1.12.  No Noetherian assumption is needed.

`P_130` is the hand-rolled three-clause
`IsKrullDomainPred` (see `Def.lean`), and all three clauses are re-proved for `A[X]` in
`DartLean/Slop/RingProperties/P_130/KrullPolynomial.lean`; see
`KrullPoly.isKrullDomainPred_polynomial`.  The content is the classification of the height-one
primes of `A[X]` into two families, `P[X]` for `P` height one in `A` and the contractions of the
maximal ideals of `K[X]` (`K = Frac A`), together with the identification of the corresponding
localizations as DVRs. -/
@[dart_metaproperty]
theorem MP_12_P_130 : MP_12 P_130 := by
  dsimp [MP_12, P_130, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hdom, hkrull⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, inferInstance, KrullPoly.isKrullDomainPred_polynomial hkrull⟩

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000130`).

`PROP_000130` ("Krull domain") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_130.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_130 : MP_10 P_130 := MP_10_of_isMulCommutative P_130 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000130`).

`PROP_000130` ("Krull domain") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_130.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_130 : MP_8 P_130 := MP_8_of_isMulCommutative P_130 fun ⟨h, _⟩ ↦ h

/-! ## Arbitrary corners (`MP_7`) — REFUTED

DART-unrecorded (`METAPROP_000007` has no record for `PROP_000130`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `P_130`'s predicate opens with `∃ _ : IsDomain R`, and `IsDomain` extends `Nontrivial`, so the zero
ring fails `P_130` and `MP_7 P_130` is false — the refutation is structural, with no
ring-theoretic content, and it says nothing about `MP_8` below, which forbids `e = 0`
(`ne_zero_of_full`).

Formalized as `not_MP_7_P_130` in `DartLean/Slop/RingProperties/P_130/MetaRefutations.lean`
(witness in `Type u` via `ULift ℚ`/`QWitness` or `QPowerSeries`).

That `e = 0` counts is DART's own convention: DART records `METAPROP_000007` **false** for
`PROP_000002` (division ring), `PROP_000054` (field) and `PROP_000044` (IBN), whose only
possible counterexample is exactly this one.
-/

/-- **Power series rings.**  DART-unrecorded (`METAPROP_000014` has no record for `PROP_000130`)
— a *suggestion* for DART rather than a correction of it.

**`A⟦X⟧` is a Krull domain whenever `A` is**: Bourbaki, *Commutative Algebra* Ch. VII §1 no. 9;
Fossum, *The Divisor Class Group of a Krull Domain* (Springer 1973), §1; Gilmer, *Multiplicative
Ideal Theory*, §44.  No extra hypothesis (in particular no Noetherian assumption) is needed.

Proof (`KrullPS.isKrullDomainPred_powerSeries`, `DartLean/Slop/CommutativeAlgebra/KrullPowerSeries.lean`): `A⟦X⟧`
carries a finite-character defining family of discrete valuations — the `X`-adic order and, for
each height-one `P` of `A`, the prime multiplicities of the UFD `A_P⟦X⟧` (regular local of
dimension 2) other than `X` — and any such domain satisfies the height-one-primes definition
`IsKrullDomainPred` (`KrullFam.isKrullDomainPred`, `DartLean/Slop/CommutativeAlgebra/KrullValuationFamily.lean`). -/
@[dart_metaproperty]
theorem MP_14_P_130 : MP_14 P_130 := by
  dsimp [MP_14, P_130, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hdom, hkrull⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, inferInstance, KrullPS.isKrullDomainPred_powerSeries hkrull⟩

end DartLean
