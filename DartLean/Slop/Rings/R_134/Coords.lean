module

public import DartLean.Slop.Rings.R_134.Structure
public import Mathlib.LinearAlgebra.Matrix.Notation
public import DartLean.Slop.Framework.ZMod

@[expose] public section

namespace DartLean

namespace R_134

/-! # Coordinates on the square-zero ideal `N = 𝔽₂a ⊕ 𝔽₂b` of `RING_000134`

`coA`, `coB : R_134 →+ 𝔽₂` read the `a`- and `b`-coordinates of an element of `N` (they are the
`(1,0)` and `(2,0)` entries of `toMat`).  With them the left action of `R_134` on `N` becomes
explicit: writing `ea x = coA (x a)`, `eb x = coB (x a)`, an element `x` acts on `N` by the matrix
`[[ea, eb], [eb, ea]]` (`coA_mul_of_mem_N`, `coB_mul_of_mem_N`), with `ea x + eb x = (toPoly x)(1)`
(`ea_add_eb`).  The right action is by the scalar `(toPoly x)(0)` (`N_mul`).

`z = a + b` spans the unique minimal left ideal (`x · z = (toPoly x)(1) · z`, `mul_z`). -/

/-- The `a`-coordinate. -/
noncomputable def coA : R_134 →+ ZMod 2 where
  toFun x := toMat x 1 0
  map_zero' := by simp
  map_add' x y := by simp

/-- The `b`-coordinate. -/
noncomputable def coB : R_134 →+ ZMod 2 where
  toFun x := toMat x 2 0
  map_zero' := by simp
  map_add' x y := by simp

theorem coA_apply (x : R_134) : coA x = toMat x 1 0 := rfl
theorem coB_apply (x : R_134) : coB x = toMat x 2 0 := rfl

@[simp] theorem coA_a : coA a = 1 := by rw [coA_apply, toMat_a]; rfl
@[simp] theorem coB_a : coB a = 0 := by rw [coB_apply, toMat_a]; rfl
@[simp] theorem coA_b : coA b = 0 := by rw [coA_apply, toMat_b]; rfl
@[simp] theorem coB_b : coB b = 1 := by rw [coB_apply, toMat_b]; rfl

theorem coA_algebraMap_mul (r : ZMod 2) (x : R_134) :
    coA (algebraMap (ZMod 2) R_134 r * x) = r * coA x := by
  rcases DartLean.SemiArtinianCompletion.zmod2_cases r with rfl | rfl <;> simp

theorem coB_algebraMap_mul (r : ZMod 2) (x : R_134) :
    coB (algebraMap (ZMod 2) R_134 r * x) = r * coB x := by
  rcases DartLean.SemiArtinianCompletion.zmod2_cases r with rfl | rfl <;> simp

/-- Left multiplication by `c` swaps the two coordinates (on all of `R_134`). -/
@[simp] theorem coA_c_mul (x : R_134) : coA (c * x) = coB x := by
  rw [coA_apply, coB_apply, map_mul, toMat_c, Matrix.mul_apply, Fin.sum_univ_three]
  simp [matC]

@[simp] theorem coB_c_mul (x : R_134) : coB (c * x) = coA x := by
  rw [coA_apply, coB_apply, map_mul, toMat_c, Matrix.mul_apply, Fin.sum_univ_three]
  simp [matC]

/-- An element of `N` is determined by its coordinates. -/
theorem eq_coords_of_mem_N {n : R_134} (hn : n ∈ N) :
    n = algebraMap (ZMod 2) R_134 (coA n) * a + algebraMap (ZMod 2) R_134 (coB n) * b := by
  obtain ⟨α, β, rfl⟩ := hn
  simp [coA_algebraMap_mul, coB_algebraMap_mul]

theorem N_ext {n m : R_134} (hn : n ∈ N) (hm : m ∈ N) (hA : coA n = coA m) (hB : coB n = coB m) :
    n = m := by
  rw [eq_coords_of_mem_N hn, eq_coords_of_mem_N hm, hA, hB]

theorem eq_zero_of_mem_N {n : R_134} (hn : n ∈ N) (hA : coA n = 0) (hB : coB n = 0) : n = 0 :=
  N_ext hn zero_mem_N (by simpa using hA) (by simpa using hB)

/-- `R_134` has characteristic `2`. -/
theorem two_eq_zero : (2 : R_134) = 0 := by
  have h := congrArg (algebraMap (ZMod 2) R_134) (show (2 : ZMod 2) = 0 by decide)
  rwa [map_zero, map_ofNat] at h

theorem add_self (x : R_134) : x + x = 0 := by rw [← two_mul, two_eq_zero, zero_mul]

theorem mul_mem_N (x : R_134) {n : R_134} (hn : n ∈ N) : x * n ∈ N := by
  rw [mul_N hn]; exact evalc_mul_mem_N _ hn

theorem mem_N_mul {n : R_134} (hn : n ∈ N) (x : R_134) : n * x ∈ N := by
  rw [N_mul hn]; exact algebraMap_mul_mem_N _ hn

theorem evalc_mul_c (p : Polynomial (ZMod 2)) : evalc p * c = c * evalc p := by
  rw [← evalc_X, ← map_mul, ← map_mul, mul_comm]

/-- `x · b = c · (x · a)`. -/
theorem mul_b_eq (x : R_134) : x * b = c * (x * a) := by
  rw [mul_N b_mem_N, mul_N a_mem_N, ← c_mul_a, ← mul_assoc, evalc_mul_c, mul_assoc]

/-- `ea x`: the `a`-coordinate of `x · a`. -/
noncomputable def ea (x : R_134) : ZMod 2 := coA (x * a)

/-- `eb x`: the `b`-coordinate of `x · a`. -/
noncomputable def eb (x : R_134) : ZMod 2 := coB (x * a)

theorem coA_mul_of_mem_N (x : R_134) {n : R_134} (hn : n ∈ N) :
    coA (x * n) = ea x * coA n + eb x * coB n := by
  conv_lhs => rw [eq_coords_of_mem_N hn]
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← Algebra.commutes, ← Algebra.commutes, mul_assoc,
    mul_assoc, map_add, coA_algebraMap_mul, coA_algebraMap_mul, mul_b_eq, coA_c_mul, ea, eb]
  ring

theorem coB_mul_of_mem_N (x : R_134) {n : R_134} (hn : n ∈ N) :
    coB (x * n) = eb x * coA n + ea x * coB n := by
  conv_lhs => rw [eq_coords_of_mem_N hn]
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← Algebra.commutes, ← Algebra.commutes, mul_assoc,
    mul_assoc, map_add, coB_algebraMap_mul, coB_algebraMap_mul, mul_b_eq, coB_c_mul, ea, eb]
  ring

/-- The scalar by which `x` acts on `𝔽₂ z` (and on `N/𝔽₂ z`): `(toPoly x)(1)`. -/
noncomputable def χ₁ : R_134 →+* ZMod 2 := (Polynomial.evalRingHom 1).comp toPoly

/-- The scalar by which `x` acts on `N` from the right: `(toPoly x)(0)`. -/
noncomputable def χ₀ : R_134 →+* ZMod 2 := (Polynomial.evalRingHom 0).comp toPoly

theorem χ₀_apply (x : R_134) : χ₀ x = (toPoly x).coeff 0 := by
  rw [χ₀, RingHom.comp_apply, Polynomial.coeff_zero_eq_eval_zero]; rfl

theorem χ₁_apply (x : R_134) : χ₁ x = (toPoly x).eval 1 := rfl

theorem N_mul' {n : R_134} (hn : n ∈ N) (x : R_134) :
    n * x = algebraMap (ZMod 2) R_134 (χ₀ x) * n := by
  rw [χ₀_apply]; exact N_mul hn x

theorem coA_add_coB_c_pow_mul_a (k : ℕ) : coA (c ^ k * a) + coB (c ^ k * a) = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, coA_c_mul, coB_c_mul, add_comm, ih]

theorem ea_add_eb (x : R_134) : ea x + eb x = χ₁ x := by
  rw [ea, eb, mul_N a_mem_N, χ₁_apply]
  generalize toPoly x = p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, add_mul, map_add, map_add, Polynomial.eval_add, ← hp, ← hq]; ring
  | monomial k r =>
      have he : evalc (Polynomial.C r * Polynomial.X ^ k)
          = algebraMap (ZMod 2) R_134 r * c ^ k := by
        rw [map_mul, map_pow, evalc_C, evalc_X]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, he, mul_assoc,
        coA_algebraMap_mul, coB_algebraMap_mul, ← mul_add, coA_add_coB_c_pow_mul_a]
      simp

/-- `z = a + b`. -/
noncomputable def z : R_134 := a + b

theorem z_mem_N : z ∈ N := N_add a_mem_N b_mem_N

@[simp] theorem coA_z : coA z = 1 := by simp [z]
@[simp] theorem coB_z : coB z = 1 := by simp [z]

theorem z_ne_zero : z ≠ 0 := fun h => by simpa [h] using coA_z

/-- `x · z = (toPoly x)(1) · z`. -/
theorem mul_z (x : R_134) : x * z = algebraMap (ZMod 2) R_134 (χ₁ x) * z := by
  refine N_ext (mul_mem_N x z_mem_N) (algebraMap_mul_mem_N _ z_mem_N) ?_ ?_
  · rw [coA_mul_of_mem_N x z_mem_N, coA_algebraMap_mul, ← ea_add_eb]; simp
  · rw [coB_mul_of_mem_N x z_mem_N, coB_algebraMap_mul, ← ea_add_eb]; simp; ring

theorem mul_z_eq_zero_or_self (x : R_134) : x * z = 0 ∨ x * z = z := by
  rw [mul_z]; rcases DartLean.SemiArtinianCompletion.zmod2_cases (χ₁ x) with h | h <;> simp [h]

@[simp] theorem χ₁_c : χ₁ c = 1 := by simp [χ₁_apply]
@[simp] theorem χ₀_c : χ₀ c = 0 := by simp [χ₀_apply]

theorem toPoly_c_add_one : toPoly (c + 1) = Polynomial.X + 1 := by simp

theorem χ₁_c_add_one : χ₁ (c + 1) = 0 := by
  rw [map_add, χ₁_c, map_one]; decide

end R_134

end DartLean
