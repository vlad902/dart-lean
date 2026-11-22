module

public import Mathlib.Algebra.Quaternion

/-!
# Coordinate-wise ring homomorphisms of quaternion algebras

Given a ring homomorphism `f : R →+* S` and coefficients `c₁ c₂ c₃ : R`, applying `f` to every
coordinate of an element of `ℍ[R,c₁,c₂,c₃]` gives a ring homomorphism into `ℍ[S, f c₁, f c₂, f c₃]`
— since the multiplication formula for `QuaternionAlgebra` is a fixed polynomial (in `±1`
coefficients drawn from `c₁,c₂,c₃`) in the four coordinates, and `f` is a ring homomorphism.

Used by `RR_39` (`ℍ[ℤ] ⊆ ℍ[ℚ]`, via `Int.castRingHom ℚ`) and `RR_155` (`ℍ[ℚ] ⊆ ℍ[ℝ]`, via
`Rat.castHom ℝ`), both instances of `Quaternion R := ℍ[R,-1,-1]` (so `c₂ = 0` throughout).
-/

@[expose] public section

namespace DartLean

open scoped Quaternion

namespace QuaternionAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c₁ c₂ c₃ : R}

/-- Pushing a `QuaternionAlgebra` element's four coordinates forward along a ring homomorphism
`f : R →+* S` is itself a ring homomorphism `ℍ[R,c₁,c₂,c₃] →+* ℍ[S, f c₁, f c₂, f c₃]`. -/
def mapRingHom : ℍ[R,c₁,c₂,c₃] →+* ℍ[S, f c₁, f c₂, f c₃] where
  toFun x := ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' x y := by
    rcases x with ⟨a₁, a₂, a₃, a₄⟩
    rcases y with ⟨b₁, b₂, b₃, b₄⟩
    simp only [QuaternionAlgebra.mk_mul_mk]
    ext <;> simp [map_add, map_sub, map_mul]

@[simp] theorem mapRingHom_re (x : ℍ[R,c₁,c₂,c₃]) : (mapRingHom f x).re = f x.re := rfl
@[simp] theorem mapRingHom_imI (x : ℍ[R,c₁,c₂,c₃]) : (mapRingHom f x).imI = f x.imI := rfl
@[simp] theorem mapRingHom_imJ (x : ℍ[R,c₁,c₂,c₃]) : (mapRingHom f x).imJ = f x.imJ := rfl
@[simp] theorem mapRingHom_imK (x : ℍ[R,c₁,c₂,c₃]) : (mapRingHom f x).imK = f x.imK := rfl

theorem mapRingHom_injective (hf : Function.Injective f) :
    Function.Injective (mapRingHom f (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)) := by
  intro x y hxy
  have h1 := congrArg QuaternionAlgebra.re hxy
  have h2 := congrArg QuaternionAlgebra.imI hxy
  have h3 := congrArg QuaternionAlgebra.imJ hxy
  have h4 := congrArg QuaternionAlgebra.imK hxy
  simp only [mapRingHom_re, mapRingHom_imI, mapRingHom_imJ, mapRingHom_imK] at h1 h2 h3 h4
  ext
  · exact hf h1
  · exact hf h2
  · exact hf h3
  · exact hf h4

end QuaternionAlgebra

namespace Quaternion

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- Pushing every coordinate of `x : Quaternion R := ℍ[R,-1,-1]` forward along `f : R →+* S` is a
ring homomorphism `Quaternion R →+* Quaternion S`. Stated directly at the `Quaternion` abbreviation
(rather than derived from `QuaternionAlgebra.mapRingHom`) so the codomain is literally
`Quaternion S`, not `ℍ[S, f (-1), f 0, f (-1)]` — avoiding the need to transport along the
(propositional, not definitional) facts `f (-1) = -1` and `f 0 = 0`. -/
def mapRingHom : Quaternion R →+* Quaternion S where
  toFun x := ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' x y := by
    rcases x with ⟨a₁, a₂, a₃, a₄⟩
    rcases y with ⟨b₁, b₂, b₃, b₄⟩
    simp only [QuaternionAlgebra.mk_mul_mk]
    ext <;> simp [map_add, map_sub, map_mul, map_neg]

@[simp] theorem mapRingHom_re (x : Quaternion R) : (mapRingHom f x).re = f x.re := rfl
@[simp] theorem mapRingHom_imI (x : Quaternion R) : (mapRingHom f x).imI = f x.imI := rfl
@[simp] theorem mapRingHom_imJ (x : Quaternion R) : (mapRingHom f x).imJ = f x.imJ := rfl
@[simp] theorem mapRingHom_imK (x : Quaternion R) : (mapRingHom f x).imK = f x.imK := rfl

theorem mapRingHom_injective (hf : Function.Injective f) : Function.Injective (mapRingHom f) := by
  intro x y hxy
  have h1 := congrArg QuaternionAlgebra.re hxy
  have h2 := congrArg QuaternionAlgebra.imI hxy
  have h3 := congrArg QuaternionAlgebra.imJ hxy
  have h4 := congrArg QuaternionAlgebra.imK hxy
  simp only [mapRingHom_re, mapRingHom_imI, mapRingHom_imJ, mapRingHom_imK] at h1 h2 h3 h4
  ext
  · exact hf h1
  · exact hf h2
  · exact hf h3
  · exact hf h4

end Quaternion

end DartLean
