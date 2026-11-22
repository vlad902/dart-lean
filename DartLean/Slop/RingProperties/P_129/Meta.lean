module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_129.Def
public import DartLean.Slop.PowerSeries.PowerSeriesRegularSequence
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesOpposite
public import DartLean.Slop.CommutativeAlgebra.LciCompletionIdeal
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_129` ("local complete intersection")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000129`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000129`).

`PROP_000129` ("local complete intersection") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_129.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_129 : MP_10 P_129 := MP_10_of_isMulCommutative P_129 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000129`).

`PROP_000129` ("local complete intersection") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_129.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_129 : MP_8 P_129 := MP_8_of_isMulCommutative P_129 fun ⟨h, _⟩ ↦ h

/-! ### Power series (`MP_14`) — **TRUE** -/

open PowerSeries IsLocalRing RingTheory.Sequence in
/-- **`R⟦X⟧` is a local complete intersection whenever `R` is.**

Bruns–Herzog, *Cohen–Macaulay Rings*, Thm. 2.3.4 (equivalently Avramov, *Infinite Free
Resolutions*, §7) says a Noetherian local ring `S` is a complete intersection iff `S ⧸ (x)` is,
for a regular `x ∈ 𝔪_S ∖ 𝔪_S²`; applied to `S = R⟦X⟧` and `x = X` (a nonzerodivisor lying
outside `𝔐²`, with `R⟦X⟧ ⧸ (X) ≅ R`) this gives the statement.  Formalizing that route would need
the invariance of the first deviation `ε₁` along `R ↦ R⟦X⟧`, i.e. Koszul mapping-cone machinery
on top of `epsilon1` — and note the hypothesis `X ∉ 𝔐²` is *essential* there: `ε₁` is **not**
invariant under quotienting by a general regular element (`k⟦t⟧ → k⟦t⟧ ⧸ (t²)` jumps `ε₁` from
`0` to `1`).

The proof below takes the **completion** route instead, which needs no Koszul input at all and no
Krull-dimension computation:

* `R` is a complete intersection iff its completion `R̂` is
  (`adicCompletion_isCompleteIntersectionLocalRing_iff`), and by Cohen's structure theorem
  `R̂ ≅ S ⧸ (rs)` for a regular local `S` and a regular sequence `rs`
  (`isCompleteIntersectionLocalRing_iff`);
* the completion of `R⟦X⟧` is `R̂⟦X⟧`
  (`AdicCompletionPowerSeries.adicCompletionPowerSeriesEquiv`, valid for *every* local ring);
* `S⟦X⟧` is again regular local (`PowerSeries.isRegularLocalRing_of_isRegularLocalRing`), the
  constants of `rs` stay a regular sequence there (`PowerSeriesRegularSequence.isRegular_map_C`),
  and `S⟦X⟧ ⧸ (rs) ≅ (S ⧸ (rs))⟦X⟧` (`PowerSeriesRegularSequence.quotOfListMapCEquiv`), so `R̂⟦X⟧`
  is presented as a regular local ring modulo a regular sequence
  (`quotient_isCompleteIntersectionLocalRing_iff`). -/
theorem isCompleteIntersectionLocalRing_powerSeries (R : Type u) [CommRing R]
    [IsCompleteIntersectionLocalRing R] : IsCompleteIntersectionLocalRing R⟦X⟧ := by
  obtain ⟨S, _, hSreg, f, rs, hsurj, hker, hreg⟩ :=
    (isCompleteIntersectionLocalRing_iff R).mp ‹_›
  have _ : IsRegularLocalRing S := hSreg
  have _ : IsRegularLocalRing S⟦X⟧ := PowerSeries.isRegularLocalRing_of_isRegularLocalRing
  have hregC : IsRegular S⟦X⟧ (rs.map (C : S →+* S⟦X⟧)) :=
    PowerSeriesRegularSequence.isRegular_map_C hreg
  have hne : Ideal.ofList (rs.map (C : S →+* S⟦X⟧)) ≠ ⊤ := fun h =>
    hregC.top_ne_smul (by rw [h]; simp)
  have hCI : IsCompleteIntersectionLocalRing
      (S⟦X⟧ ⧸ Ideal.ofList (rs.map (C : S →+* S⟦X⟧))) :=
    (quotient_isCompleteIntersectionLocalRing_iff S⟦X⟧ _ hne).mpr ⟨_, rfl, hregC⟩
  have eS : (S ⧸ Ideal.ofList rs) ≃+* AdicCompletion (maximalIdeal R) R :=
    (Ideal.quotEquivOfEq hker).symm.trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have e1 := PowerSeriesRegularSequence.quotOfListMapCEquiv (A := S) rs
  have e2 := powerSeriesCongr eS
  have key : ∀ I : Ideal R⟦X⟧, I = AdicCompletionPowerSeries.nId R →
      Nonempty ((AdicCompletion (maximalIdeal R) R)⟦X⟧ ≃+* AdicCompletion I R⟦X⟧) := by
    rintro I rfl
    exact ⟨(AdicCompletionPowerSeries.adicCompletionPowerSeriesEquiv R).symm⟩
  obtain ⟨e3⟩ := key _ AdicCompletionPowerSeries.nId_eq_maximalIdeal.symm
  exact (adicCompletion_isCompleteIntersectionLocalRing_iff R⟦X⟧).mpr
    (isCompleteIntersectionLocalRing_of_ringEquiv (e1.trans (e2.trans e3)))

/-- **Power series rings.**  DART-unrecorded (`METAPROP_000014` has no record for `PROP_000129`).  See `isCompleteIntersectionLocalRing_powerSeries`. -/
@[dart_metaproperty]
theorem MP_14_P_129 : MP_14 P_129 := by
  dsimp [MP_14, P_129, RingProperty.left]
  rintro R _ ⟨hcomm, hci⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsCompleteIntersectionLocalRing R := hci
  exact ⟨inferInstance, isCompleteIntersectionLocalRing_powerSeries R⟩

/-- **`MP_13` (adic completion) is TRUE for `P_129` (local complete intersection).**
DART-unrecorded.  For a proper `I`, `R → R̂_I` is flat local with `𝔪 R̂_I = 𝔪_{R̂_I}` and the same
residue field, and each term of `ε₁ + dim = μ(𝔪)` is preserved: `ε₁` by flat base change of Koszul
homology, `μ(𝔪)` since `R ⧸ 𝔪² ≅ R̂_I ⧸ 𝔪² R̂_I`, and `dim` since `R` is Cohen–Macaulay
(`isCompleteIntersectionLocalRing_adicCompletion`, `DartLean/Slop/CommutativeAlgebra/LciCompletionIdeal.lean`). -/
@[dart_metaproperty]
theorem MP_13_P_129 : MP_13 P_129 := by
  intro R _ I _ hI hR
  have := hR.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine P_129.well_defined (NCAdicCompletion.equivAdicCompletion I).symm ?_
  obtain ⟨_, hci⟩ := hR
  have _ : IsCompleteIntersectionLocalRing R := hci
  exact ⟨⟨⟨mul_comm⟩⟩, isCompleteIntersectionLocalRing_adicCompletion I hI⟩

end DartLean
