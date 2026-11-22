module

public import DartLean.Slop.Rings.R_22.Triangular

@[expose] public section

namespace DartLean

/-! # Normal-form coordinates for `RING_000022`

Every element of `R_22 = ℤ⟨x,y⟩/(y², yx)` is uniquely `nf p q = p(x) + q(x)·y`
(`exists_normalForm`, `normalForm_eq_zero_iff`), and

`nf p q · nf p' q' = nf (p p') (p q' + p'(0) q)`  (`nf_mul`),

so `R_22 ≅ ℤ[x] ⊕ ℤ[x]y` with `ℤ[x]` acting on `ℤ[x]y` on the left by multiplication and on the
right through `p' ↦ p'(0)`. -/

namespace R_22

open Polynomial

/-- The element `p(x) + q(x)·y`. -/
noncomputable def nf (p q : Polynomial ℤ) : R_22 := evalx p + evalx q * y

theorem exists_nf (z : R_22) : ∃ p q, z = nf p q := exists_normalForm z

theorem nf_add (p q p' q' : Polynomial ℤ) : nf p q + nf p' q' = nf (p + p') (q + q') := by
  simp only [nf, map_add, add_mul]; abel

theorem nf_neg (p q : Polynomial ℤ) : -nf p q = nf (-p) (-q) := by
  simp only [nf, map_neg, neg_mul, neg_add]

theorem nf_sub (p q p' q' : Polynomial ℤ) : nf p q - nf p' q' = nf (p - p') (q - q') := by
  rw [sub_eq_add_neg, nf_neg, nf_add, ← sub_eq_add_neg, ← sub_eq_add_neg]

theorem nf_mul (p q p' q' : Polynomial ℤ) :
    nf p q * nf p' q' = nf (p * p') (p * q' + C (p'.coeff 0) * q) := by
  simp only [nf, add_mul, mul_add, map_add, map_mul, evalx_C]
  have h1 : evalx q * y * evalx p' = (p'.coeff 0 : R_22) * evalx q * y := by
    rw [mul_assoc, y_mul_evalx, ← mul_assoc, ← (Int.cast_commute _ _).eq, mul_assoc]
  have h2 : evalx q * y * (evalx q' * y) = 0 := by
    rw [mul_assoc, ← mul_assoc y, y_mul_evalx, mul_assoc, y_mul_y, mul_zero, mul_zero]
  rw [h1, h2, add_zero, ← mul_assoc (evalx p)]
  abel

theorem nf_eq_zero_iff {p q : Polynomial ℤ} : nf p q = 0 ↔ p = 0 ∧ q = 0 :=
  normalForm_eq_zero_iff

theorem nf_eq_iff {p q p' q' : Polynomial ℤ} : nf p q = nf p' q' ↔ p = p' ∧ q = q' := by
  rw [← sub_eq_zero, nf_sub, nf_eq_zero_iff, sub_eq_zero, sub_eq_zero]

@[simp] theorem nf_zero : nf 0 0 = 0 := by simp [nf]

@[simp] theorem nf_one : nf 1 0 = 1 := by simp [nf]

theorem y_eq_nf : y = nf 0 1 := by simp [nf]

theorem x_eq_nf : x = nf X 0 := by simp [nf]

theorem intCast_eq_nf (n : ℤ) : (n : R_22) = nf (C n) 0 := by simp [nf]

@[simp] theorem pi_nf (p q : Polynomial ℤ) : pi (nf p q) = p := by
  simp [nf, pi_evalx]

@[simp] theorem eps_nf (p q : Polynomial ℤ) : eps (nf p q) = p.coeff 0 := eps_normalForm p q

@[simp] theorem ycoeff_nf (p q : Polynomial ℤ) : ycoeff (nf p q) = q := by
  have h : ycoeff (evalx p) = 0 := by
    rw [ycoeff_apply, repT_evalx]; simp
  rw [nf, map_add, h, zero_add, ycoeff_evalx_mul_y]

theorem eq_nf (z : R_22) : z = nf (pi z) (ycoeff z) := by
  obtain ⟨p, q, rfl⟩ := exists_nf z
  rw [pi_nf, ycoeff_nf]

end R_22

end DartLean
