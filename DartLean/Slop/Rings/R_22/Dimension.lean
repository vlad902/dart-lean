module

public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.UniformDimConstructions
public import DartLean.Slop.Rings.R_22.Coords
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.RingTheory.KrullDimension.Polynomial

@[expose] public section

namespace DartLean

/-- **DART's `DIM_000001` for `RING_000022`: `2`.**  `π : ℤ⟨x,y⟩/(y², yx) ↠ ℤ[x]` kills `y` and
has square-zero kernel `ℤ[x]·y` (`R_22.mul_eq_zero_of_pi_eq_zero`), so the classical Krull
dimension is that of `ℤ[x]`, namely `dim ℤ + 1 = 2`. -/
@[dart_ring_fact]
theorem R_22_krullDim_eq : ringClassicalKrullDim R_22 = 2 := by
  rw [ringClassicalKrullDim_eq_of_surjective_of_ker_mul R_22.pi
      (fun p => ⟨R_22.evalx p, R_22.pi_evalx p⟩)
      (fun _ _ hx hy => R_22.mul_eq_zero_of_pi_eq_zero hx hy),
    ringClassicalKrullDim_eq_ringKrullDim, Polynomial.ringKrullDim_of_isNoetherianRing,
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
  rfl

/-- **`DIM_000005` for `RING_000022`: weak global dimension `∞`.**  `y` is a loop at the
square-zero ideal `ker π = ℤ[x]·y` (`π : R_22 ↠ ℤ[x]`): `(ker π) y = 0 = y (ker π)`, and the
`y`-coefficient `ycoeff` is left `ℤ[x]`-linear on `ker π` with `ycoeff y = 1`, so
`R_22 ⧸ ker π ≅ ℤ[x]` is a direct summand of `ker π`. -/
@[dart_ring_fact]
theorem R_22_weakGlobalDim_eq : weakGlobalDim R_22 = ⊤ := by
  refine GlobalDimNonReduced.weakGlobalDim_eq_top_of_loop_char R_22.pi R_22.pi_surjective
    (v := R_22.y) R_22.pi_y ?_ (fun a ha => R_22.mul_eq_zero_of_pi_eq_zero ha R_22.pi_y)
    (fun a ha => R_22.mul_eq_zero_of_pi_eq_zero R_22.pi_y ha)
    (R_22.ycoeff.comp (RingHom.ker R_22.pi).subtype.toAddMonoidHom) ?_ ?_
  · rw [R_22.y_eq_nf, Ne, R_22.nf_eq_zero_iff]; simp
  · rintro r ⟨x, hx⟩
    have hx' : R_22.pi x = 0 := hx
    change R_22.ycoeff (r * x) = R_22.pi r * R_22.ycoeff x
    rw [R_22.eq_nf r, R_22.eq_nf x, R_22.nf_mul, R_22.ycoeff_nf, R_22.pi_nf, R_22.ycoeff_nf,
      hx']
    simp
  · change R_22.ycoeff R_22.y = 1
    rw [R_22.y_eq_nf, R_22.ycoeff_nf]

section
open Polynomial in
/-- **DART's `DIM_000006` for `RING_000022`**, left: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_22_udim_eq : udim R_22 R_22 = 2 :=
  UDC.udim_pair_eq_two R_22.nf ((Polynomial.C).comp Polynomial.constantCoeff)
    R_22.exists_nf (fun h => R_22.nf_eq_iff.mp h) R_22.nf_add
    (fun p q p' q' => by rw [R_22.nf_mul]; rfl) R_22.nf_zero X_ne_zero (by simp)
end

end DartLean
