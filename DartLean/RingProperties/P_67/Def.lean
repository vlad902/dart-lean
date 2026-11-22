module

public import DartLean.RingProperty
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

namespace DartLean

-- TODO: We should have something like this upstream.
/-- Mathlib's `Function.Surjective.isBezout` transfer lemma is stated only for `CommRing`
(it factors through `Ideal.map`'s ring-hom bundling, which needs a commutative codomain), but
`IsBezout` itself is meaningful for any `Semiring`. This reproves the transfer for a *bijective*
hom directly from the definition (f.g. ideals are principal), with no commutativity needed. -/
theorem IsBezout.of_bijective {R : Type*} {S : Type*} [Semiring R] [Semiring S] [IsBezout R]
    (f : R →+* S) (hf : Function.Bijective f) : IsBezout S where
  isPrincipal_of_FG J hJ := by
    have : RingHomSurjective f := ⟨hf.surjective⟩
    set I := Ideal.comap f J with hI
    have hmap : Ideal.map f I = J := Ideal.map_comap_of_surjective f hf.surjective J
    have hIfg : I.FG := by
      change Submodule.FG I
      rw [← Submodule.fg_map_iff f.toSemilinearMap hf.injective, ← Ideal.map_eq_submodule_map f I,
        hmap]
      exact hJ
    obtain ⟨x, hx⟩ := IsBezout.isPrincipal_of_FG I hIfg
    exact ⟨f x, by rw [← hmap, hx, Ideal.map_span, Set.image_singleton]⟩

@[dart_property]
def P_67 : RingProperty where
  toPred R := IsBezout R
  well_defined φ _ := IsBezout.of_bijective φ.toRingHom φ.bijective

section

universe v w

/-- `P_67` (Bezout) is invariant under `ULift`. -/
theorem P_67.ulift_iff : RingPropertyULifts.{v, w} P_67 P_67 := fun {R : Type v} [Ring R] => by
  constructor
  · intro h
    have h' : IsBezout (ULift.{w} R) := h
    have hbij : Function.Bijective (ULift.ringEquiv.toRingHom : ULift.{w} R →+* R) :=
      ULift.ringEquiv.bijective
    exact IsBezout.of_bijective ULift.ringEquiv.toRingHom hbij
  · intro h
    have h' : IsBezout R := h
    have hbij : Function.Bijective (ULift.ringEquiv.symm.toRingHom : R →+* ULift.{w} R) :=
      ULift.ringEquiv.symm.bijective
    exact IsBezout.of_bijective ULift.ringEquiv.symm.toRingHom hbij

end

end DartLean
