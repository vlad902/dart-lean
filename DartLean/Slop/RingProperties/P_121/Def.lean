module

public import DartLean.RingProperty
public import MathlibPRs.PR31884.RingTheory.Gorenstein.Defs
public import DartLean.RingProperties.P_111.Def -- `isMulCommutative_ulift_iff`

@[expose] public section

namespace DartLean

/-- DART `PROP_000121` ("Gorenstein"): *a Noetherian ring whose localizations at primes all are
Noetherian and have finite injective dimension*.

The definition is transcribed literally against `IsGorensteinRing` (mathlib PR #31884,
`MathlibPRs/PR31884/RingTheory/Gorenstein/Defs.lean`), which is *itself* stated as "the
localization at every prime `IsGorensteinLocalRing`", i.e. `R` (as a module over itself) has
finite injective dimension at every prime — matching DART's wording almost verbatim. Each
localization's own Noetherianness is automatic from `IsNoetherianRing R` (localizations of a
Noetherian ring are Noetherian), so `IsNoetherianRing R` is the one conjunct DART's English adds
that `IsGorensteinRing` doesn't already bundle.

`commutative_only`/`symmetric` are both `true` in DART, so this is a
`SymmetricRingProperty.ofCommRingProperty`, transported via `isNoetherianRing_of_ringEquiv`
(Mathlib) and `isGorensteinRing_of_ringEquiv` (PR #31884). -/
@[dart_property]
def P_121 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsNoetherianRing R ∧ IsGorensteinRing R)
  (fun {R S} _ _ φ h ↦ by
    obtain ⟨hnoeth, hG⟩ := h
    exact ⟨isNoetherianRing_of_ringEquiv R φ, isGorensteinRing_of_ringEquiv R φ⟩)

section

universe v w

/-- Heterogeneous version of `isGorensteinRing_of_ringEquiv` (mathlib PR #31884): its own
`R'`-universe is pinned to `R`'s ambient one, but the proof only calls the already-heterogeneous
`IsGorensteinLocalRing.of_ringEquiv`, so the same proof works with `R` and `R'` in different
universes. -/
theorem isGorensteinRing_of_ringEquiv' {R : Type*} [CommRing R] {R' : Type*} [CommRing R']
    (e : R ≃+* R') [IsGorensteinRing R] : IsGorensteinRing R' := by
  apply (isGorensteinRing_def R').mpr (fun p' hp' ↦ ?_)
  let p := Ideal.comap (e : R →+* R') p'
  have := (isGorensteinRing_def R).mp ‹_› p (Ideal.comap_isPrime p' (e : R →+* R'))
  have hmap : p.primeCompl.map e.toMonoidHom = p'.primeCompl := by
    ext x
    have : (∃ y, e y ∉ p' ∧ e y = x) ↔ x ∉ p' := ⟨fun ⟨y, hy, eq⟩ ↦ eq ▸ hy,
      fun h ↦ ⟨e.symm x, (RingEquiv.apply_symm_apply e x).symm ▸ h, RingEquiv.apply_symm_apply e x⟩⟩
    simpa only [p]
  exact IsGorensteinLocalRing.of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime p) (Localization.AtPrime p') e hmap)

theorem P_121.ulift_iff : RingPropertyULifts.{v, w} P_121 P_121 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hnoeth, hG⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    have := hnoeth; have := hG
    exact ⟨hcommR, isNoetherianRing_of_ringEquiv (ULift.{w} R) ULift.ringEquiv,
      isGorensteinRing_of_ringEquiv' ULift.ringEquiv⟩
  · rintro ⟨hcomm, hnoeth, hG⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have := hnoeth; have := hG
    exact ⟨hcommU, isNoetherianRing_of_ringEquiv R ULift.ringEquiv.symm,
      isGorensteinRing_of_ringEquiv' ULift.ringEquiv.symm⟩

end

end DartLean
