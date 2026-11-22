module

public import DartLean.RingProperty
public import Mathlib.RingTheory.Jacobson.Radical
public import DartLean.RingProperties.P_111.Def -- `isMulCommutative_ulift_iff`

@[expose] public section

namespace DartLean

/-- DART `PROP_000128` ("rad-nil"): `Nil(R) = J(R)`, i.e. the set of nilpotent elements of `R`
coincides with the Jacobson radical. DART marks this `commutative_only` (the statement is only
really meaningful where `Nil(R)` is itself an ideal), so following this project's recipe for
`commutative_only` properties the commutativity is existentially quantified as
`IsMulCommutative R` rather than demanded of the ambient signature, and the whole thing is
wrapped in `SymmetricRingProperty.ofCommRingProperty` — symmetry then comes for free from the
canonical `R ≃+* Rᵐᵒᵖ` for commutative rings, with no bespoke opposite-ring proof (and in
particular without needing the unformalized left/right Jacobson-radical agreement that blocks
symmetry for `P_6`/`P_22`).

The predicate itself is stated as a set equality between the carrier of `Ring.jacobson R` and
`{x | IsNilpotent x}`; neither side actually needs the `CommRing` structure to be *stated*, so
no `letI : CommRing R` is required in the body. -/
@[dart_property]
def P_128 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ (Ring.jacobson R : Set R) = {x : R | IsNilpotent x})
  (fun {R S} _ _ φ hset ↦ by
    have hiff : ∀ x : R, x ∈ Ring.jacobson R ↔ IsNilpotent x := fun x => Set.ext_iff.mp hset x
    have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
      (by simp)
    simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
    ext y
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hy
      rw [← heq] at hy
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ φ.surjective).mp hy
      exact IsNilpotent.map ((hiff x).mp hx) (φ : R →+* S)
    · intro hy
      have hn : IsNilpotent (φ.symm y) := IsNilpotent.map hy (φ.symm : S →+* R)
      have hx : φ.symm y ∈ Ring.jacobson R := (hiff _).mpr hn
      rw [← heq]
      have := Ideal.mem_map_of_mem (φ : R →+* S) hx
      simpa using this)

section

universe v w

theorem P_128_transfer {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (hset : (Ring.jacobson R : Set R) = {x : R | IsNilpotent x}) :
    (Ring.jacobson S : Set S) = {x : S | IsNilpotent x} := by
  have hiff : ∀ x : R, x ∈ Ring.jacobson R ↔ IsNilpotent x := fun x => Set.ext_iff.mp hset x
  have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥) (by simp)
  simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
  ext y
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hy
    rw [← heq] at hy
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ φ.surjective).mp hy
    exact IsNilpotent.map ((hiff x).mp hx) (φ : R →+* S)
  · intro hy
    have hn : IsNilpotent (φ.symm y) := IsNilpotent.map hy (φ.symm : S →+* R)
    have hx : φ.symm y ∈ Ring.jacobson R := (hiff _).mpr hn
    rw [← heq]
    have := Ideal.mem_map_of_mem (φ : R →+* S) hx
    simpa using this

theorem P_128.ulift_iff : RingPropertyULifts.{v, w} P_128 P_128 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hset⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, P_128_transfer ULift.ringEquiv hset⟩
  · rintro ⟨hcomm, hset⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, P_128_transfer ULift.ringEquiv.symm hset⟩

end

end DartLean
