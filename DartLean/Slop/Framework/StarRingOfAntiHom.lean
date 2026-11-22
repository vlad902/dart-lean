module

public import Mathlib.Algebra.Star.Basic

@[expose] public section

namespace DartLean

universe u

/-! # A `StarRing` from an involutive anti-endomorphism

An anti-endomorphism of `R` is a ring hom `φ : R →+* Rᵐᵒᵖ`.  If `r ↦ (φ r).unop` is involutive it
is a `star` operation (`PROP_000163`, "involutive").  Involutivity can be checked on the ring hom
`R →+* R` obtained by applying `φ` twice (`antiHomSq`), e.g. on generators. -/

/-- The ring hom `r ↦ (φ (φ r).unop).unop` obtained by applying an anti-endomorphism twice. -/
noncomputable def antiHomSq {R : Type u} [Ring R] (φ : R →+* Rᵐᵒᵖ) : R →+* R :=
  (RingEquiv.opOp R).symm.toRingHom.comp ((RingHom.op φ).comp φ)

theorem antiHomSq_apply {R : Type u} [Ring R] (φ : R →+* Rᵐᵒᵖ) (r : R) :
    antiHomSq φ r = (φ (φ r).unop).unop := rfl

/-- The `StarRing` structure `star r = (φ r).unop` of an involutive anti-endomorphism. -/
@[reducible] def starRingOfAntiHom {R : Type u} [Ring R] (φ : R →+* Rᵐᵒᵖ)
    (h : antiHomSq φ = RingHom.id R) : StarRing R where
  star r := (φ r).unop
  star_involutive r := by
    change antiHomSq φ r = r
    rw [h]; rfl
  star_mul a b := by
    change (φ (a * b)).unop = (φ b).unop * (φ a).unop
    rw [map_mul]; rfl
  star_add a b := by
    change (φ (a + b)).unop = (φ a).unop + (φ b).unop
    rw [map_add]; rfl

end DartLean
