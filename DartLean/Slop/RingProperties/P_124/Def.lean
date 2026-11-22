module

public import DartLean.RingProperty
public import DartLean.RingProperties.P_111.Def -- `isMulCommutative_ulift_iff`

@[expose] public section

namespace DartLean

/-- DART's "atomic domain": a domain in which every nonzero nonunit is a finite product of
irreducible elements. Mathlib's `WfDvdMonoid` (ACCP) implies this but is strictly stronger, so this states the factorization existence directly instead of
reusing it. -/
@[dart_property]
def P_124 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsDomain R ∧ ∀ a : R, a ≠ 0 → ¬IsUnit a →
    ∃ f : List R, (∀ b ∈ f, Irreducible b) ∧ f.prod = a)
  (fun {R S} _ _ φ ⟨hdom, hatomic⟩ ↦ by
    refine ⟨φ.isDomain_iff.mp hdom, ?_⟩
    intro a ha0 haU
    have ha0' : φ.symm a ≠ 0 := fun he => ha0 (by simpa using congrArg φ he)
    have haU' : ¬IsUnit (φ.symm a) := fun hu => haU (by simpa using hu.map (φ : R →+* S))
    obtain ⟨f, hirr, hprod⟩ := hatomic (φ.symm a) ha0' haU'
    refine ⟨f.map φ, ?_, ?_⟩
    · intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact (hirr c hc).map φ
    · rw [← map_list_prod φ f, hprod, φ.apply_symm_apply])

section

universe v w

theorem P_124_transfer {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (hatomic : ∀ a : R, a ≠ 0 → ¬IsUnit a →
      ∃ f : List R, (∀ b ∈ f, Irreducible b) ∧ f.prod = a) :
    ∀ a : S, a ≠ 0 → ¬IsUnit a → ∃ f : List S, (∀ b ∈ f, Irreducible b) ∧ f.prod = a := by
  intro a ha0 haU
  have ha0' : φ.symm a ≠ 0 := fun he => ha0 (by simpa using congrArg φ he)
  have haU' : ¬IsUnit (φ.symm a) := fun hu => haU (by simpa using hu.map (φ : R →+* S))
  obtain ⟨f, hirr, hprod⟩ := hatomic (φ.symm a) ha0' haU'
  refine ⟨f.map φ, ?_, ?_⟩
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact (hirr c hc).map φ
  · rw [← map_list_prod φ f, hprod, φ.apply_symm_apply]

theorem P_124.ulift_iff : RingPropertyULifts.{v, w} P_124 P_124 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hdom, hatomic⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, ULift.ringEquiv.isDomain_iff.mp hdom, P_124_transfer ULift.ringEquiv hatomic⟩
  · rintro ⟨hcomm, hdom, hatomic⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, ULift.ringEquiv.symm.isDomain_iff.mp hdom,
      P_124_transfer ULift.ringEquiv.symm hatomic⟩

end

end DartLean
