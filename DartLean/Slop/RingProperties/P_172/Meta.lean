module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_172.Def
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.RingProperties.P_173.Meta

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_172` ("valuation domain")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000172`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000172`).

`PROP_000172` ("valuation domain") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_172.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_172 : MP_10 P_172 := MP_10_of_isMulCommutative P_172 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000172`).

`PROP_000172` ("valuation domain") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_172.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_172 : MP_8 P_172 := MP_8_of_isMulCommutative P_172 fun ⟨h, _⟩ ↦ h

theorem P_172_qWitness : P_172 QWitness.{u} := by dsimp [P_172, P_173]; exact ⟨inferInstance, ⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000172`).

`P_172 = P_173 ∧ IsDomain`, and both conjuncts localize:

* the `PreValuationRing` half is `DartLean.Kaplansky.preValuationRing_localization`
  (`DartLean/Slop/Valuation/GillLocalization.lean`, the first step of Gill's Lemma 2) — clear denominators;
* the `IsDomain` half is `IsLocalization.isDomain_of_le_nonZeroDivisors`, whose hypothesis
  `S ≤ R⁰` is exactly what `MP_9`'s standing `Nontrivial (Localization S)` supplies in a domain
  (`le_nonZeroDivisors_of_nontrivial_localization`).

Note the `Nontrivial` side condition is genuinely load-bearing here and *only* here: without it
`0 ∈ S` is allowed, the localization is the zero ring, and the `IsDomain` conjunct fails (the
`PreValuationRing` conjunct survives).  Classical: every localization of a valuation domain is a
valuation domain, indeed of the form `R_P` — Bourbaki, *Commutative Algebra* VI §1 no. 2; Gilmer,
*Multiplicative Ideal Theory* §17; Fuchs–Salce, *Modules over Non-Noetherian Domains*, Ch. II. -/
@[dart_metaproperty]
theorem MP_9_P_172 : MP_9 P_172 := by
  dsimp [MP_9, P_172, P_173, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, ⟨hcomm', hval⟩, hdom⟩ := h
  have := hdom
  have hle : S ≤ nonZeroDivisors R := le_nonZeroDivisors_of_nontrivial_localization S
  have := hval
  exact ⟨inferInstance, ⟨inferInstance,
      Kaplansky.preValuationRing_localization (T := Localization S) S⟩,
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hle⟩

/-- **`I`-adic completions (`MP_13`) — TRUE.**  DaRT-unrecorded.  The completion is a valuation
ring by `MP_13_P_173`, and a domain by `NCAdicCompletion.Uniserial.isDomain_of_uniserial`: for
nonzero `x, y` nonzero at levels `a, b`, lifts `X ∉ Iᵃ`, `Y ∉ Iᵇ` at level `b + a` satisfy
`I^{b+a} ⊆ Iᵇ X` (ideals are totally ordered), so `Y X ∈ I^{b+a}` would force `Y ∈ Iᵇ`. -/
@[dart_metaproperty]
theorem MP_13_P_172 : MP_13 P_172 := by
  intro R _ I _ hI hR
  obtain ⟨hcomm, h173, hdom⟩ := hR
  have h173' : P_173.left (NCAdicCompletion I R) := MP_13_P_173 I hI h173
  have hchain : P_76.left R := by
    obtain ⟨_, hval⟩ := h173
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact fun J K ↦ (PreValuationRing.iff_ideal_total.mp hval).total J K
  refine ⟨h173'.1, h173', ?_⟩
  exact NCAdicCompletion.Uniserial.isDomain_of_uniserial I hchain hI


end DartLean
