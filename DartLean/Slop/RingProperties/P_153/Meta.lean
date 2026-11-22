module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_153.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_153` ("almost Dedekind domain")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000153`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000153`).

`PROP_000153` ("almost Dedekind domain") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_153.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_153 : MP_10 P_153 := MP_10_of_isMulCommutative P_153 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000153`).

`PROP_000153` ("almost Dedekind domain") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_153.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_153 : MP_8 P_153 := MP_8_of_isMulCommutative P_153 fun ⟨h, _⟩ ↦ h

theorem P_153_qWitness : P_153 QWitness.{u} :=
  ⟨inferInstance, inferInstance, Or.inl (Field.toIsField _)⟩

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000153`).

"A localization of an almost Dedekind domain is an almost Dedekind domain" — Gilmer,
*Multiplicative Ideal Theory*, §36 (almost Dedekind domains); Gilmer, *Integral domains which are
almost Dedekind*, Proc. AMS 15 (1964), 813–818.

The subtlety is that a maximal ideal `𝔫` of `T = S⁻¹R` contracts to a prime `𝔭 = 𝔫 ∩ R` of `R`
that is *a priori* only prime, not maximal, whereas the hypothesis only supplies DVRs at maximal
ideals.  Two observations close the gap.

* If `𝔭 = ⊥` then `𝔫 = 𝔭·T = ⊥` is maximal, so `T` is a field
  (`Ideal.isField_iff_maximal_bot`) — and that is exactly the *first* disjunct of DART's
  definition, which is why `PROP_000153` says "…or a field".  So after a `by_cases` on
  `IsField T` we may assume `𝔭 ≠ ⊥`.
* A nonzero prime of an almost Dedekind domain **is** maximal: pick a maximal `𝔪 ⊇ 𝔭`; then
  `𝔭 R_𝔪` is a nonzero prime of the DVR `R_𝔪`, hence maximal
  (`Ideal.IsPrime.to_maximal_ideal`, a DVR being a PID domain), hence equal to `𝔪 R_𝔪`; and
  contracting back (`IsLocalization.under_map_of_isPrime_disjoint`) gives `𝔭 = 𝔪`.

Then `T_𝔫 ≅ R_𝔭 = R_𝔪` (`IsLocalization.isLocalization_isLocalization_atPrime_isLocalization`)
is a DVR.  `MP_9`'s `Nontrivial (Localization S)` side condition **is** used: it gives `0 ∉ S`,
hence `S ≤ nonZeroDivisors R` and `IsDomain (S⁻¹R)`. -/
@[dart_metaproperty]
theorem MP_9_P_153 : MP_9 P_153 := by
  dsimp [MP_9, P_153, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, hdom, hp⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsDomain R := hdom
  have hS : S ≤ nonZeroDivisors R := le_nonZeroDivisors_of_nontrivial_localization S
  have hdomT : IsDomain (Localization S) := IsLocalization.isDomain_localization hS
  refine ⟨inferInstance, hdomT, ?_⟩
  rcases hp with hfield | hloc
  · -- `R` is a field, so every element of `S` is already a unit and `S⁻¹R ≃+* R`.
    refine Or.inl ?_
    have e : R ≃+* Localization S :=
      (IsLocalization.atUnits R S (S := Localization S)
        (le_isUnit_submonoid_of_isField hfield S)).toRingEquiv
    exact MulEquiv.isField hfield e.symm.toMulEquiv
  by_cases hT : IsField (Localization S)
  · exact Or.inl hT
  refine Or.inr fun 𝔫 h𝔫 => ?_
  have h𝔫p : 𝔫.IsPrime := h𝔫.isPrime
  set 𝔭 : Ideal R := Ideal.comap (algebraMap R (Localization S)) 𝔫 with h𝔭def
  have h𝔭 : 𝔭.IsPrime := Ideal.comap_isPrime _ _
  -- `𝔭 ≠ ⊥`: otherwise `𝔫 = 𝔭·T = ⊥` would be maximal, making `T` a field.
  have h𝔭ne : 𝔭 ≠ ⊥ := by
    intro h0
    refine hT ?_
    rw [Ring.isField_iff_maximal_bot]
    have hmu := IsLocalization.map_under S (Localization S) 𝔫
    rw [Ideal.under_def, ← h𝔭def, h0, Ideal.map_bot] at hmu
    exact hmu ▸ h𝔫
  -- A maximal ideal above `𝔭`, where the hypothesis gives a DVR.
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal 𝔭 h𝔭.ne_top
  have h𝔪p : 𝔪.IsPrime := h𝔪.isPrime
  have hdom𝔪 : IsDomain (Localization.AtPrime 𝔪) :=
    IsLocalization.isDomain_localization 𝔪.primeCompl_le_nonZeroDivisors
  have hdvr𝔪 := hloc 𝔪 h𝔪
  have _ := hdom𝔪
  have _ := hdvr𝔪
  -- `𝔭 R_𝔪` is a nonzero prime of the DVR `R_𝔪`, hence maximal, hence `𝔭 = 𝔪`.
  have hdisj : Disjoint (𝔪.primeCompl : Set R) (𝔭 : Set R) := by
    rw [Set.disjoint_left]
    exact fun x hx hx𝔭 => hx (hle hx𝔭)
  have hdisjM : Disjoint (𝔪.primeCompl : Set R) (𝔪 : Set R) := by
    rw [Set.disjoint_left]
    exact fun x hx hx𝔪 => hx hx𝔪
  have hPmap : (Ideal.map (algebraMap R (Localization.AtPrime 𝔪)) 𝔭).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint 𝔪.primeCompl _ 𝔭 h𝔭 hdisj
  have hinj𝔪 : Function.Injective (algebraMap R (Localization.AtPrime 𝔪)) :=
    IsLocalization.injective _ 𝔪.primeCompl_le_nonZeroDivisors
  have hPne : Ideal.map (algebraMap R (Localization.AtPrime 𝔪)) 𝔭 ≠ ⊥ := by
    obtain ⟨x, hx𝔭, hx0⟩ := (Submodule.ne_bot_iff _).mp h𝔭ne
    rw [Submodule.ne_bot_iff]
    exact ⟨algebraMap R _ x, Ideal.mem_map_of_mem _ hx𝔭,
      fun hz => hx0 (hinj𝔪 (by rw [hz, map_zero]))⟩
  have hPmax : (Ideal.map (algebraMap R (Localization.AtPrime 𝔪)) 𝔭).IsMaximal := by
    have _ := hPmap
    exact IsPrime.to_maximal_ideal hPne
  have hPeqM : Ideal.map (algebraMap R (Localization.AtPrime 𝔪)) 𝔭
      = Ideal.map (algebraMap R (Localization.AtPrime 𝔪)) 𝔪 := by
    rw [IsLocalRing.eq_maximalIdeal hPmax, Localization.AtPrime.map_eq_maximalIdeal]
  have hpm : 𝔭 = 𝔪 := by
    have h1 := IsLocalization.under_map_of_isPrime_disjoint 𝔪.primeCompl
      (Localization.AtPrime 𝔪) h𝔭 hdisj
    have h2 := IsLocalization.under_map_of_isPrime_disjoint 𝔪.primeCompl
      (Localization.AtPrime 𝔪) h𝔪p hdisjM
    rw [← h1, hPeqM]
    exact h2
  -- `T_𝔫` is a localization of `R` at `𝔭.primeCompl = 𝔪.primeCompl`, so `T_𝔫 ≃+* R_𝔪`.
  have hcompl : 𝔭.primeCompl = 𝔪.primeCompl := by
    apply SetLike.ext'
    change ((𝔭 : Set R))ᶜ = ((𝔪 : Set R))ᶜ
    rw [hpm]
  have hlocN : IsLocalization 𝔪.primeCompl (Localization.AtPrime 𝔫) := by
    rw [← hcompl]
    exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization S
      (T := Localization.AtPrime 𝔫) 𝔫
  have _ := hlocN
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (IsLocalization.algEquiv 𝔪.primeCompl (Localization.AtPrime 𝔪)
      (Localization.AtPrime 𝔫)).toRingEquiv

end DartLean
