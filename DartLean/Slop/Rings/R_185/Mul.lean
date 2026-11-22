module

public import DartLean.Slop.Rings.R_185.Coords

@[expose] public section

namespace DartLean

namespace R_185

/-! # Coordinate calculus on `RING_000185`

Every element of `R_185` is determined by its five coordinates `α, δ, cx, cy, cz` (`ext_coords`),
and the faithful representation `rep` reads off the product formulas

* `cx(uv) = α(u) cx(v) + cx(u) δ(v)`,
* `cy(uv) = δ(u) cy(v) + cy(u) δ(v)`,
* `cz(uv) = α(u) cz(v) + cz(u) α(v)`,

so identities in `R_185` reduce to identities in `ℚ`. -/

/-- The faithful representation in coordinates. -/
theorem rep_eq (s : R_185) : rep s =
    !![alphaHom s, czHom s, 0, cxHom s; 0, alphaHom s, 0, 0; 0, 0, deltaHom s, cyHom s;
      0, 0, 0, deltaHom s] := by
  conv_lhs => rw [decomp s]
  simp only [map_add, map_smul, map_one, rep_e, rep_x, rep_y, rep_z]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Me, Mx, My, Mz]

/-- Two elements with the same five coordinates are equal. -/
theorem ext_coords {u v : R_185} (h1 : alphaHom u = alphaHom v) (h2 : deltaHom u = deltaHom v)
    (h3 : cxHom u = cxHom v) (h4 : cyHom u = cyHom v) (h5 : czHom u = czHom v) : u = v := by
  rw [decomp u, decomp v, h1, h2, h3, h4, h5]

theorem cxHom_mul (u v : R_185) :
    cxHom (u * v) = alphaHom u * cxHom v + cxHom u * deltaHom v := by
  change rep (u * v) 0 3 = _
  rw [map_mul, rep_eq u, rep_eq v]
  simp [Matrix.mul_apply, Fin.sum_univ_four]

theorem cyHom_mul (u v : R_185) :
    cyHom (u * v) = deltaHom u * cyHom v + cyHom u * deltaHom v := by
  change rep (u * v) 2 3 = _
  rw [map_mul, rep_eq u, rep_eq v]
  simp [Matrix.mul_apply, Fin.sum_univ_four]

theorem czHom_mul (u v : R_185) :
    czHom (u * v) = alphaHom u * czHom v + czHom u * alphaHom v := by
  change rep (u * v) 0 1 = _
  rw [map_mul, rep_eq u, rep_eq v]
  simp [Matrix.mul_apply, Fin.sum_univ_four]

@[simp] theorem alphaHom_algebraMap (c : ℚ) : alphaHom (algebraMap ℚ R_185 c) = c :=
  alphaHom.commutes c
@[simp] theorem deltaHom_algebraMap (c : ℚ) : deltaHom (algebraMap ℚ R_185 c) = c :=
  deltaHom.commutes c
@[simp] theorem cxHom_algebraMap (c : ℚ) : cxHom (algebraMap ℚ R_185 c) = 0 := by
  rw [← mul_one (algebraMap ℚ R_185 c), ← Algebra.smul_def, cxHom_smul, cxHom_one, mul_zero]
@[simp] theorem cyHom_algebraMap (c : ℚ) : cyHom (algebraMap ℚ R_185 c) = 0 := by
  rw [← mul_one (algebraMap ℚ R_185 c), ← Algebra.smul_def, cyHom_smul, cyHom_one, mul_zero]
@[simp] theorem czHom_algebraMap (c : ℚ) : czHom (algebraMap ℚ R_185 c) = 0 := by
  rw [← mul_one (algebraMap ℚ R_185 c), ← Algebra.smul_def, czHom_smul, czHom_one, mul_zero]

/-- `s · z = α(s) · z`. -/
theorem mul_z' (s : R_185) : s * z = alphaHom s • z := by
  refine ext_coords ?_ ?_ ?_ ?_ ?_ <;>
    simp [cxHom_mul, cyHom_mul, czHom_mul, cxHom_smul, cyHom_smul, czHom_smul]

/-- An element with `α = δ` and no `x`-coordinate is central. -/
theorem mem_center_of_coords {c : R_185} (h1 : alphaHom c = deltaHom c) (h2 : cxHom c = 0) :
    c ∈ Set.center R_185 := by
  rw [Semigroup.mem_center_iff]
  intro g
  refine ext_coords ?_ ?_ ?_ ?_ ?_
  · simp only [map_mul]; ring
  · simp only [map_mul]; ring
  · rw [cxHom_mul, cxHom_mul, h2, h1]; ring
  · rw [cyHom_mul, cyHom_mul]; ring
  · rw [czHom_mul, czHom_mul, h1]; ring

end R_185

end DartLean
