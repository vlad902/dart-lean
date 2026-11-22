module

public import DartLean.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

namespace DartLean

/-- DART `PROP_000096` ("quasi-duo"): *maximal right ideals are two-sided*.

Formalized on the left, per this project's convention of applying Mathlib's own default side:
in Mathlib `Ideal R = Submodule R R` is the lattice of **left** ideals of `R` (for a
noncommutative `R`), so the statement here is "every maximal left ideal is two-sided". A left
ideal already absorbs multiplication on the left, so being two-sided is exactly the extra
condition `∀ x ∈ I, ∀ r, x * r ∈ I`.

DART records this property as `symmetric: false`, so `.left`/`.right` are tracked separately. -/
@[dart_property]
def P_96 : RingProperty where
  toPred R := ∀ I : Ideal R, I.IsMaximal → ∀ x ∈ I, ∀ r : R, x * r ∈ I
  well_defined {R S} _ _ φ h := by
    intro J hJ x hx r
    have : J.IsMaximal := hJ
    have hcomap : (J.comap (φ : R →+* S)).IsMaximal := Ideal.comap_isMaximal_of_equiv φ
    have hx' : φ.symm x ∈ J.comap (φ : R →+* S) := by
      rw [Ideal.mem_comap]
      simpa using hx
    have := h _ hcomap _ hx' (φ.symm r)
    rw [Ideal.mem_comap] at this
    simpa using this

section

universe v w

theorem P_96_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P_96 : RingProperty).left R) : (P_96 : RingProperty).left S := by
  intro J hJ x hx r
  have : J.IsMaximal := hJ
  have hcomap : (J.comap (φ : R →+* S)).IsMaximal := Ideal.comap_isMaximal_of_equiv φ
  have hx' : φ.symm x ∈ J.comap (φ : R →+* S) := by
    rw [Ideal.mem_comap]
    simpa using hx
  have := h _ hcomap _ hx' (φ.symm r)
  rw [Ideal.mem_comap] at this
  simpa using this

/-- `P_96` ("quasi-duo") is invariant under `ULift`. -/
theorem P_96.ulift_iff : RingPropertyULifts.{v, w} P_96 P_96 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P_96_transfer ULift.ringEquiv h, fun h => P_96_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
