module

public import DartLean.Slop.Excellence.ExcellenceRulesBasic
public import DartLean.Slop.Rings.R_123.Elements
public import DartLean.Slop.Rings.R_123.P_118

/-! # Regular locus of `R_123`

Namespace `R_123`: `not_isNoetherianRing` (DVR TFAE vs X, cX incomparable), `regularLocus_eq` (=
D(X)).
-/

@[expose] public section

open IsLocalRing

namespace DartLean

namespace R_123

/-- `R_123` is not Noetherian: a Noetherian, integrally closed, one-dimensional local domain is a
DVR, hence a valuation ring, but `X` and `cX` (`c` transcendental) do not divide each other. -/
theorem not_isNoetherianRing : ¬ IsNoetherianRing R_123 := by
  intro hN
  have hval : ValuationRing R_123 := by
    have htfae := IsDiscreteValuationRing.TFAE R_123 R_123_not_isField
    have h31 : (IsIntegrallyClosed R_123 ∧ ∃! P : Ideal R_123, P ≠ ⊥ ∧ P.IsPrime) ↔
        ValuationRing R_123 := htfae.out 4 2
    refine h31.mp ⟨isIntegrallyClosed_R_123, ⟨maximalIdeal R_123, ⟨?_, inferInstance⟩, ?_⟩⟩
    · exact fun h => x_123_ne_zero (by
        have : x_123 ∈ maximalIdeal R_123 := R_123_mem_maximalIdeal.mpr (by simp [x_123])
        rwa [h, Ideal.mem_bot] at this)
    · rintro P ⟨hP0, hP⟩
      exact le_antisymm (le_maximalIdeal hP.ne_top) (maximalIdeal_le_of_prime hP0)
  obtain ⟨c, hc | hc⟩ := PreValuationRing.cond x_123 cx_123
  · exact not_x_dvd_cx ⟨c, hc.symm⟩
  · exact not_cx_dvd_x ⟨c, hc.symm⟩

/-- **The regular locus of `R_123` is `{0} = D(X)`.** -/
theorem regularLocus_eq : regularLocus R_123 =
    (PrimeSpectrum.basicOpen x_123 : Set (PrimeSpectrum R_123)) := by
  ext ⟨P, hP⟩
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  constructor
  · intro hreg hX
    have hX' : x_123 ∈ P := hX
    have hP0 : P ≠ ⊥ := fun h => x_123_ne_zero (by rw [h] at hX'; exact hX')
    have hPm : P = maximalIdeal R_123 :=
      le_antisymm (le_maximalIdeal hP.ne_top) (maximalIdeal_le_of_prime hP0)
    have hreg' : IsRegularLocalRing (Localization.AtPrime P) := hreg
    have hle : P.primeCompl ≤ IsUnit.submonoid R_123 := fun x hx => by
      have hx' : x ∉ P := hx
      rw [hPm] at hx'
      exact (IsLocalRing.notMem_maximalIdeal).mp hx'
    let e := IsLocalization.atUnits R_123 P.primeCompl (S := Localization.AtPrime P) hle
    exact not_isNoetherianRing (isNoetherianRing_of_ringEquiv _ e.symm.toRingEquiv)
  · intro hX
    have hP0 : P = ⊥ := by
      by_contra h
      exact hX (x_123_mem_of_prime h)
    subst hP0
    exact ExcellenceRulesBasic.isRegularLocalRing_localization_bot R_123

end R_123

/-- **`RING_000123` is J-1** (`PROP_000141`): `Spec R = {0, 𝔪}`, `R_0` is a field and
`R_𝔪 = R` is not Noetherian, so the regular locus is `{0} = D(X)`, open. -/
@[dart_ring_property]
theorem P_141_R_123 : P_141 R_123 := by
  refine ⟨inferInstance, ?_⟩
  change IsOpen (regularLocus R_123)
  rw [R_123.regularLocus_eq]
  exact (PrimeSpectrum.basicOpen _).isOpen

end DartLean
