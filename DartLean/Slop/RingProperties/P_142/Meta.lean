module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.RingProperties.P_141.Meta

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_142` ("J-0")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000142`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000142`).

`PROP_000142` ("J-0") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_142.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_142 : MP_10 P_142 := MP_10_of_isMulCommutative P_142 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000142`).

`PROP_000142` ("J-0") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_142.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_142 : MP_8 P_142 := MP_8_of_isMulCommutative P_142 fun ⟨h, _⟩ ↦ h

/-! ## Products (`MP_5`/`MP_6`) -/

/-- **Arbitrary products — TRUE.**  DART-unrecorded (`METAPROP_000006` has no record for
`PROP_000142`).

J-0 is the *existential* J-condition: it asks only that `regularLocus R` contain **some** nonempty
open set.  So a single factor suffices, and **no finiteness of the index type is used anywhere** —
this proves `MP_6`, and `MP_5_P_142` follows for free by `MP_5_of_MP_6`.

Pick any `i₀ : ι` (the `Nonempty ι` hypothesis of both `MP_5` and `MP_6`) and let
`φ = Pi.evalRingHom R i₀`.  Two facts about `φ`, both finiteness-free and both in
`DartLean/Slop/Products/PiSpectrumOpenEmbedding.lean`:

* `PrimeSpectrum.comap φ` is an **open** embedding
  (`PiSpec.isOpenEmbedding_comap_evalRingHom`).  It is a closed embedding because `φ` is
  surjective, and its range `V(1 - idem R i₀)` is *also* the basic open `D(idem R i₀)`, since for
  a prime `p` the relation `e · (1 - e) = 0` forces exactly one of `e`, `1 - e` into `p`.  Hence
  it is an open map: images of opens are open.
* `comap φ` pulls the product's regular locus back to the factor's
  (`PiSpec.regularLocus_comap_evalRingHom_preimage`), because `R i₀` is the localization of
  `∏ᵢRᵢ` away from `idem R i₀` and so the stalks agree
  (`IdemSplit.primeLocus_comap_preimage`).  Consequently
  `comap φ '' regularLocus (R i₀) ⊆ regularLocus (∏ᵢRᵢ)`.

So if `U ⊆ regularLocus (R i₀)` is nonempty open, then `comap φ '' U` is nonempty open and
contained in `regularLocus (∏ᵢRᵢ)`.

Contrast `MP_5_P_141` (J-1): there the *whole* regular locus must be open, so every prime of
`Spec (∏ᵢRᵢ)` has to be accounted for, and `Finite ι` is genuinely needed — see `not_MP_6_P_141`
(`P_141/MetaRefutations.lean`). -/
@[dart_metaproperty]
theorem MP_6_P_142 : MP_6.{u} P_142 := by
  classical
  dsimp [MP_6, P_142, RingProperty.left]
  intro ι _ R _ h
  choose hcomm h using h
  let : ∀ i, CommRing (R i) := fun i => @IsMulCommutative.instCommRing (R i) _ (hcomm i)
  refine ⟨PiSpec.isMulCommutative_pi hcomm, ?_⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  obtain ⟨U, hUopen, hUne, hUsub⟩ := h i₀
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom R i₀) '' U,
    (PiSpec.isOpenEmbedding_comap_evalRingHom i₀).isOpenMap _ hUopen, hUne.image _, ?_⟩
  exact (Set.image_mono hUsub).trans (PiSpec.image_regularLocus_subset i₀)

/-- **Finite products — TRUE.**  DART-unrecorded (`METAPROP_000005` has no record for
`PROP_000142`).  Immediate from `MP_6_P_142` via the bridge `MP_5_of_MP_6`: the `MP_6` proof
never uses finiteness of the index type. -/
@[dart_metaproperty]
theorem MP_5_P_142 : MP_5.{u} P_142 := MP_5_of_MP_6 MP_6_P_142

/-! ## A field witness (`P_142_of_field`) and the Morita/matrix columns -/

/-- **A field is J-0.**  Stronger: its regular locus is *all* of `Spec K`
(`regularLocus_eq_univ_of_field`, proved with `P_141`), and `Spec K` is nonempty
(`⊥` is prime), so `Set.univ` itself is the required nonempty open subset. -/
theorem P_142_of_field (K : Type u) [Field K] : P_142.left K := by
  refine ⟨inferInstance, ?_⟩
  change ∃ U : Set (PrimeSpectrum K), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus K
  exact ⟨Set.univ, isOpen_univ, Set.univ_nonempty,
    (regularLocus_eq_univ_of_field K).ge⟩

/-! ## Polynomial rings (`MP_12`) -/

/-- **Polynomial rings — TRUE.**  DART-unrecorded (`METAPROP_000012` has no record for
`PROP_000142`).  **No Noetherian hypothesis is needed.**

Write `π = PrimeSpectrum.comap (C : R →+* R[X])`.  Two facts about `π`, both in
`DartLean/Slop/Excellence/PolynomialRegularLocus.lean`:

* **ascent**, `π ⁻¹' regularLocus R ⊆ regularLocus R[X]`
  (`preimage_regularLocus_subset_regularLocus_polynomial`): for a prime `𝔭` of `R[X]` with
  `𝔮 = 𝔭 ∩ R`, if `R_𝔮` is a regular local ring then so is `R[X]_𝔭`.  This is the *pointwise*
  content of Mathlib's `Polynomial.isRegularRing_of_isRegularRing`, whose proof only ever uses
  regularity of `R` at that one prime.  Note that no Noetherian hypothesis on `R` enters:
  `IsRegularLocalRing` bundles `IsNoetherianRing`, so "`𝔮` is a regular point" already supplies
  every bit of Noetherianity used;
* **surjectivity** of `π` (`comap_C_surjective`): `𝔮[X] = 𝔮.map C` is a prime of `R[X]` lying
  over `𝔮`, since `R[X] ⧸ 𝔮[X] ≅ (R ⧸ 𝔮)[X]` is a domain and `𝔮[X] ∩ R = 𝔮`.

So if `U ⊆ regularLocus R` is nonempty open then `π ⁻¹' U` is open (continuity), nonempty
(surjectivity) and contained in `regularLocus R[X]` (ascent).

**No descent is needed for J-0** — that is exactly what distinguishes this cell from
`MP_12_P_141` (J-1), which needs the reverse inclusion `regularLocus R[X] ⊆ π ⁻¹' regularLocus R`
to pin the locus down exactly (`regularLocus_polynomial`, used in `P_141/Meta.lean`).

**Sharp contrast with the power series column**: `MP_14 P_142` is *false*
(`not_MP_14_P_142` in `P_142/MetaRefutations.lean`).  Witness `R = ℚ⟦t⟧ ⋉ ⨁ᵢ ℚ⟦t⟧ ⧸ (tⁱ)`
(`DartLean/Slop/Rings/R_100217/Def.lean`): the torsion module dies on
`D((t, 0))`, so `R` is J-0, but in `R⟦X⟧` the square-zero series `Σᵢ (0, eᵢ) Xⁱ` is killed
only by square-zero elements, so it survives in every stalk and the regular locus of
`R⟦X⟧` is empty — `(⨁ᵢ Mᵢ)⟦X⟧` is not `⨁ᵢ (Mᵢ⟦X⟧)`.  For polynomials there is no such subtlety:
`R[X] ⊗_R κ(𝔭) = κ(𝔭)[X]` on the nose, and `κ(𝔭)[X]` is a PID, hence regular. -/
@[dart_metaproperty]
theorem MP_12_P_142 : MP_12 P_142 := by
  dsimp [MP_12, P_142, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, U, hUopen, hUne, hUsub⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨inferInstance, PrimeSpectrum.comap (Polynomial.C : R →+* Polynomial R) ⁻¹' U,
    hUopen.preimage (PrimeSpectrum.continuous_comap _), ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hUne
    obtain ⟨P, hP⟩ := comap_C_surjective R p
    exact ⟨P, by simpa only [Set.mem_preimage, hP] using hp⟩
  · exact (Set.preimage_mono hUsub).trans
      (preimage_regularLocus_subset_regularLocus_polynomial R)

end DartLean
