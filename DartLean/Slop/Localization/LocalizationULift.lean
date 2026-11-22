module

public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

/-! # Localizations of `ULift R` at a prime

A localization of `ULift.{u} R` at a prime `𝔭` is isomorphic to the localization of `R` at the
pulled-back prime. Used to lift `MP_11` witnesses (`∀ 𝔭, P (R_𝔭)`) across universes. -/

namespace DartLean

/-- The localization of `ULift R` at a prime `𝔭` is isomorphic to the localization of `R` at the
corresponding prime of `R`. -/
noncomputable def locULiftEquiv.{u, v} {R : Type v} [CommRing R] (𝔭 : Ideal (ULift.{u} R))
    [𝔭.IsPrime] :
    Localization.AtPrime 𝔭 ≃+*
      Localization.AtPrime (𝔭.comap (ULift.ringEquiv.symm : R ≃+* ULift.{u} R).toRingHom) := by
  let e : ULift.{u} R ≃+* R := ULift.ringEquiv
  refine IsLocalization.ringEquivOfRingEquiv (M := 𝔭.primeCompl)
    (T := (𝔭.comap (ULift.ringEquiv.symm : R ≃+* ULift.{u} R).toRingHom).primeCompl) _ _ e ?_
  ext x
  simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Ideal.mem_comap]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa [e] using hy
  · intro hx; exact ⟨e.symm x, hx, by simp⟩

end DartLean
