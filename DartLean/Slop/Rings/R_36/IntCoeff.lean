module

public import DartLean.Slop.Rings.R_36.Def
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

namespace DartLean

open Polynomial

/-! # The constant-coefficient surjection `ℤ + xℚ[x] ↠ ℤ`

`RING_000036` is the subring of `ℚ[x]` of polynomials with *integer* constant term, so taking the
constant term is a surjective ring homomorphism onto `ℤ` whose kernel is the nonzero prime
`M = xℚ[x]`.  This exhibits `ℤ + xℚ[x]` as a `D + M` ring with `D = ℤ` and is the workhorse for
several of its DART cells (`PROP_000166`, and the "has `ℤ` as a quotient" reasons). -/

/-- The constant coefficient of an element of `ℤ + xℚ[x]` is an integer, recovered as
`Rat.num`. -/
theorem R_36_num_cast (f : R_36) :
    ((((f : Polynomial ℚ).coeff 0).num : ℤ) : ℚ) = (f : Polynomial ℚ).coeff 0 := by
  obtain ⟨n, hn⟩ := f.property
  rw [hn]
  simp

/-- **The constant-coefficient homomorphism `ℤ + xℚ[x] →+* ℤ`.** -/
def R_36intCoeff : R_36 →+* ℤ where
  toFun f := ((f : Polynomial ℚ).coeff 0).num
  map_one' := by simp
  map_zero' := by simp
  map_add' f g := by
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_add, R_36_num_cast f, R_36_num_cast g, R_36_num_cast (f + g)]
    simp
  map_mul' f g := by
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_mul, R_36_num_cast f, R_36_num_cast g, R_36_num_cast (f * g)]
    simp [Polynomial.mul_coeff_zero]

theorem R_36intCoeff_apply (f : R_36) :
    R_36intCoeff f = ((f : Polynomial ℚ).coeff 0).num := rfl

/-- `R_36intCoeff` is surjective: the constant polynomial `C n` is a preimage of `n`. -/
theorem R_36intCoeff_surjective : Function.Surjective R_36intCoeff := by
  intro n
  exact ⟨⟨Polynomial.C (n : ℚ), ⟨n, by simp⟩⟩, by simp [R_36intCoeff_apply]⟩

/-- The variable `x`, as an element of `ℤ + xℚ[x]`. -/
noncomputable def R_36X : R_36 := ⟨Polynomial.X, ⟨0, by simp⟩⟩

theorem R_36X_ne_zero : R_36X ≠ 0 := fun h =>
  Polynomial.X_ne_zero (R := ℚ) (congrArg Subtype.val h)

theorem R_36X_mem_ker : R_36X ∈ RingHom.ker R_36intCoeff := by
  simp [RingHom.mem_ker, R_36intCoeff_apply, R_36X]

/-- The kernel of the constant-coefficient map, `M = xℚ[x]`, is nonzero. -/
theorem R_36intCoeff_ker_ne_bot : RingHom.ker R_36intCoeff ≠ ⊥ := by
  intro hbot
  have hx := R_36X_mem_ker
  rw [hbot, Ideal.mem_bot] at hx
  exact R_36X_ne_zero hx

end DartLean
