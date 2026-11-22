module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.Zsqrtd.Basic

@[expose] public section

namespace DartLean

/-! # `ℤ[X] ↠ ℤ√d`, for any `d : ℤ`

The evaluation-at-`√d` map `X ↦ sqrtd`, as a ring hom out of `ℤ[X]`. It is surjective since every
element of `ℤ√d` is `x + y·√d` (`Zsqrtd.decompose`), the image of `C x + C y * X`. Used by
`RR_115` (`ℤ[√-5] IMAGE_OF ℤ[x]`) and `RR_116` (`ℤ[i] IMAGE_OF ℤ[x]`). -/

/-- `ℤ[X] →+* ℤ√d`, `X ↦ √d`. -/
noncomputable def zsqrtdOfInt (d : ℤ) : Polynomial ℤ →+* Zsqrtd d :=
  Polynomial.eval₂RingHom (Int.castRingHom (Zsqrtd d)) Zsqrtd.sqrtd

theorem zsqrtdOfInt_surjective (d : ℤ) : Function.Surjective (zsqrtdOfInt d) := by
  rintro ⟨x, y⟩
  refine ⟨Polynomial.C x + Polynomial.C y * Polynomial.X, ?_⟩
  have h : zsqrtdOfInt d (Polynomial.C x + Polynomial.C y * Polynomial.X) =
      (x : Zsqrtd d) + (y : Zsqrtd d) * Zsqrtd.sqrtd := by
    rw [zsqrtdOfInt, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simp
  rw [h, mul_comm]
  exact (Zsqrtd.decompose (d := d)).symm

end DartLean
