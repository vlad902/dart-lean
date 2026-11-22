module

public import DartLean.Slop.Rings.R_185.Basis

@[expose] public section

namespace DartLean

namespace R_185

/-! # Coordinates on `RING_000185`

`R_185` is `ℚ ⊕ ℚe ⊕ ℚx ⊕ ℚy ⊕ ℚz` (`Basis.lean`), and as a "generalized triangular matrix ring"
it is `[[D, k], [0, D']]` with `D = ℚ[z]/(z²)` in the corner `eRe`, `D' = ℚ[y]/(y²)` in
`(1-e)R(1-e)` and `k = ℚx` in `eR(1-e)`.  The two diagonal characters

* `α : R_185 →ₐ[ℚ] ℚ`, `e ↦ 1`, `x, y, z ↦ 0`  (the `eRe`-corner character), and
* `δ : R_185 →ₐ[ℚ] ℚ`, `e, x, y, z ↦ 0`        (the `(1-e)R(1-e)`-corner character)

are ring homomorphisms, and they control all multiplication by the nilpotent part
`N = ℚx ⊕ ℚy ⊕ ℚz = ker α ∩ ker δ`:

`x · s = δ(s)·x`,  `y · s = δ(s)·y`,  `z · s = α(s)·z`.

The three coordinate functionals `cx, cy, cz` on `N` are read off the faithful `4 × 4`
representation of `Def.lean`, and `decomp` is the resulting basis expansion. -/

/-! ### The two diagonal characters -/

/-- `ℚ⟨e,x,y,z⟩ → ℚ`, `e ↦ 1`, `x, y, z ↦ 0`. -/
noncomputable def alphaFree : R_185Free →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ ![1, 0, 0, 0]

@[simp] theorem alphaFree_E0 : alphaFree R_185.E0 = 1 := by
  simp [alphaFree, R_185.E0, FreeAlgebra.lift_ι_apply]
@[simp] theorem alphaFree_X0 : alphaFree R_185.X0 = 0 := by
  simp [alphaFree, R_185.X0, FreeAlgebra.lift_ι_apply]
@[simp] theorem alphaFree_Y0 : alphaFree R_185.Y0 = 0 := by
  simp [alphaFree, R_185.Y0, FreeAlgebra.lift_ι_apply]
@[simp] theorem alphaFree_Z0 : alphaFree R_185.Z0 = 0 := by
  simp [alphaFree, R_185.Z0, FreeAlgebra.lift_ι_apply]

/-- `ℚ⟨e,x,y,z⟩ → ℚ`, killing all four generators. -/
noncomputable def deltaFree : R_185Free →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ ![0, 0, 0, 0]

@[simp] theorem deltaFree_E0 : deltaFree R_185.E0 = 0 := by
  simp [deltaFree, R_185.E0, FreeAlgebra.lift_ι_apply]
@[simp] theorem deltaFree_X0 : deltaFree R_185.X0 = 0 := by
  simp [deltaFree, R_185.X0, FreeAlgebra.lift_ι_apply]
@[simp] theorem deltaFree_Y0 : deltaFree R_185.Y0 = 0 := by
  simp [deltaFree, R_185.Y0, FreeAlgebra.lift_ι_apply]
@[simp] theorem deltaFree_Z0 : deltaFree R_185.Z0 = 0 := by
  simp [deltaFree, R_185.Z0, FreeAlgebra.lift_ι_apply]

/-- The `eRe`-corner character `α : R_185 →ₐ[ℚ] ℚ`. -/
noncomputable def alphaHom : R_185 →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨alphaFree, by rintro _ _ h; cases h <;> simp [map_mul]⟩

/-- The `(1-e)R(1-e)`-corner character `δ : R_185 →ₐ[ℚ] ℚ`. -/
noncomputable def deltaHom : R_185 →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨deltaFree, by rintro _ _ h; cases h <;> simp [map_mul]⟩

@[simp] theorem alphaHom_mk (a : R_185Free) : alphaHom (mk a) = alphaFree a := by
  rw [alphaHom, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem deltaHom_mk (a : R_185Free) : deltaHom (mk a) = deltaFree a := by
  rw [deltaHom, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem alphaHom_e : alphaHom e = 1 := by rw [e, alphaHom_mk, alphaFree_E0]
@[simp] theorem alphaHom_x : alphaHom x = 0 := by rw [x, alphaHom_mk, alphaFree_X0]
@[simp] theorem alphaHom_y : alphaHom y = 0 := by rw [y, alphaHom_mk, alphaFree_Y0]
@[simp] theorem alphaHom_z : alphaHom z = 0 := by rw [z, alphaHom_mk, alphaFree_Z0]

@[simp] theorem deltaHom_e : deltaHom e = 0 := by rw [e, deltaHom_mk, deltaFree_E0]
@[simp] theorem deltaHom_x : deltaHom x = 0 := by rw [x, deltaHom_mk, deltaFree_X0]
@[simp] theorem deltaHom_y : deltaHom y = 0 := by rw [y, deltaHom_mk, deltaFree_Y0]
@[simp] theorem deltaHom_z : deltaHom z = 0 := by rw [z, deltaHom_mk, deltaFree_Z0]

/-! ### Left multiplication by the nilpotent generators -/

theorem mem_span5 (s : R_185) : s ∈ Submodule.span ℚ ({1, e, x, y, z} : Set R_185) := by
  have h : s ∈ span5 := span5_eq_top ▸ Submodule.mem_top
  exact h

/-- `z · s = α(s) · z`. -/
theorem z_mul (s : R_185) : z * s = alphaHom s • z := by
  induction mem_span5 s using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [z_mul_e, alphaHom_e, one_smul]
    · rw [z_mul_x, alphaHom_x, zero_smul]
    · rw [z_mul_y, alphaHom_y, zero_smul]
    · rw [z_mul_z, alphaHom_z, zero_smul]
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, ha, hb, map_add, add_smul]
  | smul c a _ ha => rw [mul_smul_comm, ha, map_smul, smul_smul, smul_eq_mul]

/-- `x · s = δ(s) · x`. -/
theorem x_mul (s : R_185) : x * s = deltaHom s • x := by
  induction mem_span5 s using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [x_mul_e, deltaHom_e, zero_smul]
    · rw [x_mul_x, deltaHom_x, zero_smul]
    · rw [x_mul_y, deltaHom_y, zero_smul]
    · rw [x_mul_z, deltaHom_z, zero_smul]
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, ha, hb, map_add, add_smul]
  | smul c a _ ha => rw [mul_smul_comm, ha, map_smul, smul_smul, smul_eq_mul]

/-- `y · s = δ(s) · y`. -/
theorem y_mul (s : R_185) : y * s = deltaHom s • y := by
  induction mem_span5 s using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [y_mul_e, deltaHom_e, zero_smul]
    · rw [y_mul_x, deltaHom_x, zero_smul]
    · rw [y_mul_y, deltaHom_y, zero_smul]
    · rw [y_mul_z, deltaHom_z, zero_smul]
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, ha, hb, map_add, add_smul]
  | smul c a _ ha => rw [mul_smul_comm, ha, map_smul, smul_smul, smul_eq_mul]

/-! ### The three coordinates of the nilpotent part -/

/-- The `x`-coordinate, read off the `(0,3)` entry of the faithful representation. -/
noncomputable def cxHom : R_185 →+ ℚ where
  toFun s := rep s 0 3
  map_zero' := by simp
  map_add' a b := by rw [map_add]; simp

/-- The `y`-coordinate, the `(2,3)` entry. -/
noncomputable def cyHom : R_185 →+ ℚ where
  toFun s := rep s 2 3
  map_zero' := by simp
  map_add' a b := by rw [map_add]; simp

/-- The `z`-coordinate, the `(0,1)` entry. -/
noncomputable def czHom : R_185 →+ ℚ where
  toFun s := rep s 0 1
  map_zero' := by simp
  map_add' a b := by rw [map_add]; simp

theorem cxHom_smul (c : ℚ) (s : R_185) : cxHom (c • s) = c * cxHom s := by
  change rep (c • s) 0 3 = c * rep s 0 3
  rw [map_smul]; simp
theorem cyHom_smul (c : ℚ) (s : R_185) : cyHom (c • s) = c * cyHom s := by
  change rep (c • s) 2 3 = c * rep s 2 3
  rw [map_smul]; simp
theorem czHom_smul (c : ℚ) (s : R_185) : czHom (c • s) = c * czHom s := by
  change rep (c • s) 0 1 = c * rep s 0 1
  rw [map_smul]; simp

@[simp] theorem cxHom_one : cxHom (1 : R_185) = 0 := by
  change rep (1 : R_185) 0 3 = 0; rw [map_one]; simp
@[simp] theorem cxHom_e : cxHom e = 0 := by change rep e 0 3 = 0; rw [rep_e]; simp [Me]
@[simp] theorem cxHom_x : cxHom x = 1 := by change rep x 0 3 = 1; rw [rep_x]; simp [Mx]
@[simp] theorem cxHom_y : cxHom y = 0 := by change rep y 0 3 = 0; rw [rep_y]; simp [My]
@[simp] theorem cxHom_z : cxHom z = 0 := by change rep z 0 3 = 0; rw [rep_z]; simp [Mz]

@[simp] theorem cyHom_one : cyHom (1 : R_185) = 0 := by
  change rep (1 : R_185) 2 3 = 0; rw [map_one]; simp
@[simp] theorem cyHom_e : cyHom e = 0 := by change rep e 2 3 = 0; rw [rep_e]; simp [Me]
@[simp] theorem cyHom_x : cyHom x = 0 := by change rep x 2 3 = 0; rw [rep_x]; simp [Mx]
@[simp] theorem cyHom_y : cyHom y = 1 := by change rep y 2 3 = 1; rw [rep_y]; simp [My]
@[simp] theorem cyHom_z : cyHom z = 0 := by change rep z 2 3 = 0; rw [rep_z]; simp [Mz]

@[simp] theorem czHom_one : czHom (1 : R_185) = 0 := by
  change rep (1 : R_185) 0 1 = 0; rw [map_one]; simp
@[simp] theorem czHom_e : czHom e = 0 := by change rep e 0 1 = 0; rw [rep_e]; simp [Me]
@[simp] theorem czHom_x : czHom x = 0 := by change rep x 0 1 = 0; rw [rep_x]; simp [Mx]
@[simp] theorem czHom_y : czHom y = 0 := by change rep y 0 1 = 0; rw [rep_y]; simp [My]
@[simp] theorem czHom_z : czHom z = 1 := by change rep z 0 1 = 1; rw [rep_z]; simp [Mz]

/-- **The basis expansion of `R_185` in `{1, e, x, y, z}`.**  Both sides are `ℚ`-linear in `s`,
so it is enough to check the five spanning elements. -/
theorem decomp (s : R_185) :
    s = deltaHom s • (1 : R_185) + (alphaHom s - deltaHom s) • e
      + cxHom s • x + cyHom s • y + czHom s • z := by
  induction mem_span5 s using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      simp [map_one, sub_self]
  | zero => simp
  | add a b _ _ ha hb =>
    conv_lhs => rw [ha, hb]
    simp only [map_add, cxHom.map_add, cyHom.map_add, czHom.map_add, add_smul]
    module
  | smul c a _ ha =>
    conv_lhs => rw [ha]
    simp only [map_smul, cxHom_smul, cyHom_smul, czHom_smul, smul_add, smul_smul, smul_eq_mul,
      mul_sub]

/-- An element killed by both characters is a combination of `x, y, z`. -/
theorem decomp_of_mem_N {u : R_185} (hα : alphaHom u = 0) (hδ : deltaHom u = 0) :
    u = cxHom u • x + cyHom u • y + czHom u • z := by
  conv_lhs => rw [decomp u]
  rw [hα, hδ]
  simp

/-- An element killed by both characters and by all three coordinates is zero. -/
theorem eq_zero_of_coords {u : R_185} (hα : alphaHom u = 0) (hδ : deltaHom u = 0)
    (h1 : cxHom u = 0) (h2 : cyHom u = 0) (h3 : czHom u = 0) : u = 0 := by
  rw [decomp_of_mem_N hα hδ, h1, h2, h3]
  simp

/-- Multiplication on the right by an arbitrary element, for `u ∈ N`. -/
theorem N_mul {u : R_185} (hα : alphaHom u = 0) (hδ : deltaHom u = 0) (s : R_185) :
    u * s = (deltaHom s * cxHom u) • x + (deltaHom s * cyHom u) • y
      + (alphaHom s * czHom u) • z := by
  conv_lhs => rw [decomp_of_mem_N hα hδ]
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, x_mul, y_mul, z_mul,
    smul_smul, smul_smul, smul_smul, mul_comm (cxHom u), mul_comm (cyHom u), mul_comm (czHom u)]

theorem cxHom_N_mul {u : R_185} (hα : alphaHom u = 0) (hδ : deltaHom u = 0) (s : R_185) :
    cxHom (u * s) = deltaHom s * cxHom u := by
  rw [N_mul hα hδ s]
  simp [cxHom.map_add, cxHom_smul]

theorem cyHom_N_mul {u : R_185} (hα : alphaHom u = 0) (hδ : deltaHom u = 0) (s : R_185) :
    cyHom (u * s) = deltaHom s * cyHom u := by
  rw [N_mul hα hδ s]
  simp [cyHom.map_add, cyHom_smul]

theorem czHom_N_mul {u : R_185} (hα : alphaHom u = 0) (hδ : deltaHom u = 0) (s : R_185) :
    czHom (u * s) = alphaHom s * czHom u := by
  rw [N_mul hα hδ s]
  simp [czHom.map_add, czHom_smul]

theorem z_ne_zero : z ≠ 0 := by
  intro h
  have := czHom_z
  rw [h, map_zero] at this
  exact one_ne_zero this.symm

end R_185

end DartLean
