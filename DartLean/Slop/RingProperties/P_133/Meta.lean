module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_133.Def
public import DartLean.Slop.Products.PiSpectrum
public import DartLean.Slop.Excellence.Excellence
public import DartLean.Slop.Excellence.UniversallyJapanese
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerCommQuotient
public import DartLean.Slop.Framework.QuotientCorrespondence

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_133` (Grothendieck ring / G-ring)

DART records `MP_9` (localizations), `MP_12` (polynomial rings) and `MP_15` (finite-type
algebras) for `PROP_000133`. All three are exactly the "bookkeeping" ascent lemmas that
`DartLean/Slop/Excellence/GRingFiniteType.lean` and `DartLean/Slop/Excellence/UniversallyJapanese.lean` built to prove
Grothendieck's theorem that a finite-type algebra over a G-ring is a G-ring (Stacks
[07PV](https://stacks.math.columbia.edu/tag/07PV) = Proposition 15.51.10; Matsumura §32 appendix
p. 260 explicitly declines to prove it, "the proof is very hard, and we omit it"), for the
purposes of `T_358` (quasi-excellent `⟹` Nagata). No new mathematics is needed here:

* `IsGrothendieckRing.of_isLocalization` — a localization of a G-ring is a G-ring (`MP_9`);
* `IsGrothendieckRing.polynomial` — the polynomial ring over a G-ring is a G-ring (`MP_12`);
* `IsGrothendieckRing.of_finiteType` — a finite-type algebra over a G-ring is a G-ring (`MP_15`),
  Grothendieck's theorem itself, assembled from `.polynomial` plus `.quotient`/`.of_isLocalization`
  and Mathlib's `Algebra.FiniteType.iff_quotient_mvPolynomial''`. -/

@[dart_metaproperty]
theorem MP_9_P_133 : MP_9 P_133 := by
  dsimp [MP_9, P_133, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, hG⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsGrothendieckRing (Localization S) := hG.of_isLocalization S (Localization S)
  exact ⟨inferInstance, this⟩

@[dart_metaproperty]
theorem MP_12_P_133 : MP_12 P_133 := by
  dsimp [MP_12, P_133, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hG⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, hG.polynomial⟩

@[dart_metaproperty]
theorem MP_15_P_133 : MP_15 P_133 := by
  dsimp [MP_15, P_133, RingProperty.left]
  intro R _ A _ _ _ _ h
  obtain ⟨hcomm, hG⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, hG.of_finiteType ‹_›⟩

/-- **`PROP_000133` holds on the zero ring.**  Noetherian is automatic, and a subsingleton ring
has no prime ideals at all, so the formal-fibers condition is vacuous — feeds `MP_7_P_133` below
now that `MP_15` requires `Nontrivial A` and can no longer reach this case itself. -/
theorem P_133_of_subsingleton {R : Type u} [Ring R] (hR : Subsingleton R) : P_133 R := by
  have _ : IsMulCommutative R := ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨inferInstance, inferInstance, fun p hp => ?_⟩
  exact absurd (Subsingleton.elim p ⊤) hp.ne_top

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000133`).

`PROP_000133` ("Grothendieck") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_133.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_133 : MP_10 P_133 := MP_10_of_isMulCommutative P_133 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000133`).

`PROP_000133` ("Grothendieck") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_133.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_133 : MP_8 P_133 := MP_8_of_isMulCommutative P_133 fun ⟨h, _⟩ ↦ h

/-- **Any corner (`MP_7`).**  DART-unrecorded (`METAPROP_000007` has no record for
`PROP_000133`).

Immediate from `MP_15_P_133` (Grothendieck's theorem: a finite-type algebra over a G-ring is a
G-ring, Stacks [07PV](https://stacks.math.columbia.edu/tag/07PV)) via
`MP_7_of_MP_15_of_isMulCommutative`: for a commutative `R` the corner `eRe` is the quotient
`R ⧸ (1 - e)` (`Corner.commQuotientEquiv`), and a quotient is a finite-type algebra.

Note the degenerate `e = 0` case is genuinely covered: `R ⧸ ⊤` is the zero ring, which *is* a
finite-type `R`-algebra and *is* Grothendieck (Noetherian, and no primes at all, so the
formal-fiber condition is vacuous, `P_133_of_subsingleton`).  That is exactly why the case is
still reachable here even though `MP_15` itself now requires `Nontrivial A` and can no longer
reach it directly, whereas for a property
failing on the zero ring `MP_7` would be refuted outright (`DartLean/Slop/Matrix/CornerZero.lean`). -/
@[dart_metaproperty]
theorem MP_7_P_133 : MP_7 P_133 :=
  MP_7_of_MP_15_of_isMulCommutative P_133 (fun ⟨h, _⟩ ↦ h) P_133_of_subsingleton MP_15_P_133

/-! ### Quotients (`MP_4`) -/

/-- **Quotient rings.**  DART-unrecorded (`METAPROP_000004` has no record for `PROP_000133`).  (DART records `METAPROP_000003` false and `METAPROP_000009/12/15`
true for this property, but says nothing about quotients.)

`IsGrothendieckRing.quotient` (`DartLean/Slop/Excellence/GRingFiniteType.lean`) is exactly this statement for
an `Ideal`: for a prime `P` of `R ⧸ I` lying under `p ⊆ R` the local ring `(R ⧸ I)_P` is
`R_p ⧸ I R_p`, and geometrically regular formal fibres descend to quotients
(`HasGeometricallyRegularFormalFibers.quotient`).  It is the surjective case of Stacks
[07PP](https://stacks.math.columbia.edu/tag/07PP)(3), and also follows from `MP_15_P_133`
(Grothendieck's theorem, Stacks [07PV](https://stacks.math.columbia.edu/tag/07PV)) since `R ⧸ I` is
a finite-type `R`-algebra.  Noetherianity of the quotient is Mathlib's instance.

`MP_4`'s properness hypothesis `I ≠ ⊤` is not needed: the zero ring is a G-ring (Noetherian, and
no primes at all).  `MP_4` states the quotient as the `RingCon` quotient `I.ringCon.Quotient`;
`TwoSidedIdeal.ringConQuotientRingEquiv` identifies it with `R ⧸ I.asIdeal`. -/
@[dart_metaproperty]
theorem MP_4_P_133 : MP_4 P_133 := by
  dsimp [MP_4, RingProperty.left]
  intro R _ I hI h
  obtain ⟨hcomm, hG⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact (P_133 : RingProperty).well_defined (TwoSidedIdeal.ringConQuotientRingEquiv I).symm
    ⟨inferInstance, hG.quotient I.asIdeal⟩

/-! ## Products (`MP_5`/`MP_6`) -/

/-- **Finite products — TRUE.**  DART-unrecorded (`METAPROP_000005` has no record for
`PROP_000133`).

`IsGrothendieckRing` is "Noetherian, and the formal fibres of `R_𝔭` are geometrically regular at
every prime `𝔭`".  Noetherianity of a finite product is Mathlib's `Pi` instance; the second
conjunct is stalk-local, and every prime `P` of `∏ᵢRᵢ` misses one coordinate idempotent, so
`(∏ᵢRᵢ)_P ≃+* (R j)_𝔭` for a prime `𝔭` of a single factor
(`PiSpec.forall_localizationAtPrime`, `DartLean/Slop/Products/PiSpectrum.lean`); geometric regularity of
the formal fibres is isomorphism-invariant
(`DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv'`). -/
@[dart_metaproperty]
theorem MP_5_P_133 : MP_5.{u} P_133 := by
  classical
  dsimp [MP_5, P_133, RingProperty.left]
  intro ι _ _ R _ h
  choose hcomm h using h
  let : ∀ i, CommRing (R i) := fun i => @IsMulCommutative.instCommRing (R i) _ (hcomm i)
  have : ∀ i, IsNoetherianRing (R i) := fun i => (h i).1
  refine ⟨PiSpec.isMulCommutative_pi hcomm, inferInstance, fun P hP => ?_⟩
  have := hP
  exact PiSpec.forall_localizationAtPrime
    (Q := fun A _ => ∀ [IsLocalRing A], HasGeometricallyRegularFormalFibers A) R
    (fun {A B} _ _ e hA _ => by
      have : IsLocalRing A := e.symm.isLocalRing
      exact DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv' e hA)
    (fun j p hp _ => (h j).2 p) P

/-- A field is a G-ring: it is Noetherian, local, and `𝔪 = ⊥`-adically complete, so
`isGrothendieckRing_of_isAdicComplete` (`DartLean/Slop/Excellence/Excellence.lean`, Stacks
[07PS](https://stacks.math.columbia.edu/tag/07PS)) applies. -/
theorem P_133_of_field (K : Type u) [Field K] : P_133.left K := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal K) K := by
    rw [IsLocalRing.maximalIdeal_eq_bot]
    infer_instance
  exact ⟨inferInstance, isGrothendieckRing_of_isAdicComplete K⟩

end DartLean
