module

public import DartLean.Slop.Fields.OrderedFieldProperties
public import DartLean.Slop.CommutativeAlgebra.SquareInFractionRing
public import DartLean.Slop.Rings.R_101.Def

@[expose] public section

open Polynomial

namespace DartLean

/-- `ℚ(x)` is not a Pythagorean field (DART: "`1 + 1` is not a square"): a square root of `2` in
`ℚ(x)` would be integral over the integrally closed ring `ℚ[x]`, hence a polynomial `p` with
`p * p = 2`; evaluating at `0` would make `2` a square in `ℚ`. -/
@[dart_ring_property]
theorem not_P_59_R_101 : ¬ P_59 R_101 := by
  refine not_P_59_of_ne_mul_self (R := R_101) 1 1 fun z hz => ?_
  have hz' : (2 : RatFunc ℚ) = z * z := by
    have h : (1 : RatFunc ℚ) * 1 + 1 * 1 = z * z := hz
    rw [← h]; norm_num
  have hpoly : ∀ p : ℚ[X], (2 : ℚ[X]) ≠ p * p := by
    intro p hp
    have hev := congrArg (Polynomial.eval 0) hp
    simp only [eval_mul, eval_ofNat] at hev
    exact rat_mul_self_ne_two (p.eval 0) hev.symm
  have hmain := ne_mul_self_of_isFractionRing (R := ℚ[X]) (K := RatFunc ℚ) hpoly z
  have h2 : algebraMap ℚ[X] (RatFunc ℚ) 2 = 2 := by
    rw [show (2 : ℚ[X]) = ((2 : ℕ) : ℚ[X]) by norm_num, map_natCast]
    norm_num
  rw [h2] at hmain
  exact hmain hz'

end DartLean
