module

public import DartLean.Slop.RingProperties.P_141.Def

@[expose] public section

namespace DartLean

/-- `PROP_000142` — **J-0**: the set of regular points of `Spec R` contains a non-empty open
subset.

`regularLocus` (defined with `P_141`) is the set of primes `p` with `R_p` a regular local ring;
J-0 asks that it have non-empty interior. -/
@[dart_property]
def P_142 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus R)
  (fun {R S} _ _ φ h ↦ by
    obtain ⟨U, hUopen, hUne, hUsub⟩ := h
    -- Transport `U` through the homeomorphism `Spec S ≃ₜ Spec R` induced by `φ`.
    refine ⟨PrimeSpectrum.comap (φ : R →+* S) ⁻¹' U,
      hUopen.preimage (PrimeSpectrum.continuous_comap _), ?_, ?_⟩
    · obtain ⟨p, hp⟩ := hUne
      refine ⟨PrimeSpectrum.comap (φ.symm : S →+* R) p, ?_⟩
      have hpp : PrimeSpectrum.comap (φ : R →+* S)
          (PrimeSpectrum.comap (φ.symm : S →+* R) p) = p := by
        rw [← PrimeSpectrum.comap_comp_apply]
        simp
      simpa [hpp] using hp
    · rw [regularLocus_eq_preimage φ]
      exact Set.preimage_mono hUsub)

section

universe v w

/-- Heterogeneous transfer of `P_142`'s predicate along a ring isomorphism of commutative
rings. -/
theorem P142.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus R) :
    ∃ U : Set (PrimeSpectrum S), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus S := by
  obtain ⟨U, hUopen, hUne, hUsub⟩ := h
  refine ⟨PrimeSpectrum.comap (φ : R →+* S) ⁻¹' U,
    hUopen.preimage (PrimeSpectrum.continuous_comap _), ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hUne
    refine ⟨PrimeSpectrum.comap (φ.symm : S →+* R) p, ?_⟩
    have hpp : PrimeSpectrum.comap (φ : R →+* S)
        (PrimeSpectrum.comap (φ.symm : S →+* R) p) = p := by
      rw [← PrimeSpectrum.comap_comp_apply]
      simp
    simpa [hpp] using hp
  · rw [regularLocus_eq_preimage φ]
    exact Set.preimage_mono hUsub

/-- `P_142` is invariant under `ULift`. -/
theorem P_142.ulift_iff : RingPropertyULifts.{v, w} P_142 P_142 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P142.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P142.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
