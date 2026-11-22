module

public import DartLean.Slop.Rings.R_185.Coords
public import DartLean.RingProperty

@[expose] public section

namespace DartLean

namespace R_185

/-! # `RING_000185` is isomorphic to its opposite

`R_185 = [[ℚ[z]/(z²), ℚx], [0, ℚ[y]/(y²)]]` is a triangular ring whose two diagonal corners are
*isomorphic* (both are `ℚ[t]/(t²)`), so transposing the triangle gives back the same ring.  In
generators: `e ↦ 1 - e`, `x ↦ x`, `y ↦ z`, `z ↦ y` is an anti-automorphism of `R_185`.

All sixteen relations survive the swap; e.g. `e x = x` becomes `x (1-e) = x` (true, since
`x e = 0`) and `e z = z e = z` becomes `y (1-e) = (1-e) y = y` (true, since `y e = e y = 0`).

Besides transporting the left-hand cells of chiral properties to the right (used for
`PROP_000156` in `P_156.lean`), this is DART's `PROP_000162` (anti-automorphic) for this ring. -/

open MulOpposite

/-- The anti-automorphism on the free algebra: `e ↦ 1 - e`, `x ↦ x`, `y ↦ z`, `z ↦ y`, landing in
`R_185ᵐᵒᵖ`. -/
noncomputable def opFree : R_185Free →ₐ[ℚ] R_185ᵐᵒᵖ :=
  FreeAlgebra.lift ℚ ![op (1 - e), op x, op z, op y]

@[simp] theorem opFree_E0 : opFree R_185.E0 = op (1 - e) := by
  simp [opFree, R_185.E0, FreeAlgebra.lift_ι_apply]
@[simp] theorem opFree_X0 : opFree R_185.X0 = op x := by
  simp [opFree, R_185.X0, FreeAlgebra.lift_ι_apply]
@[simp] theorem opFree_Y0 : opFree R_185.Y0 = op z := by
  simp [opFree, R_185.Y0, FreeAlgebra.lift_ι_apply]
@[simp] theorem opFree_Z0 : opFree R_185.Z0 = op y := by
  simp [opFree, R_185.Z0, FreeAlgebra.lift_ι_apply]

theorem opFree_rel : ∀ ⦃a b : R_185Free⦄, R_185.Rel a b → opFree a = opFree b := by
  rintro _ _ h
  cases h <;>
    simp only [map_mul, map_zero, opFree_E0, opFree_X0, opFree_Y0, opFree_Z0,
      ← MulOpposite.op_mul, ← MulOpposite.op_zero, MulOpposite.op_inj] <;>
    simp only [mul_sub, sub_mul, mul_one, one_mul, e_mul_e, e_mul_x, x_mul_e, e_mul_y, y_mul_e,
      e_mul_z, z_mul_e, x_mul_x, y_mul_y, z_mul_z, x_mul_y, x_mul_z, y_mul_x, y_mul_z, z_mul_x,
      z_mul_y, sub_zero, sub_self]

/-- The anti-automorphism of `R_185`, as an algebra map to the opposite ring. -/
noncomputable def opHom : R_185 →ₐ[ℚ] R_185ᵐᵒᵖ := RingQuot.liftAlgHom ℚ ⟨opFree, opFree_rel⟩

@[simp] theorem opHom_mk (a : R_185Free) : opHom (mk a) = opFree a := by
  rw [opHom, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem opHom_e : opHom e = op (1 - e) :=
  (opHom_mk R_185.E0).trans opFree_E0
@[simp] theorem opHom_x : opHom x = op x :=
  (opHom_mk R_185.X0).trans opFree_X0
@[simp] theorem opHom_y : opHom y = op z :=
  (opHom_mk R_185.Y0).trans opFree_Y0
@[simp] theorem opHom_z : opHom z = op y :=
  (opHom_mk R_185.Z0).trans opFree_Z0

/-- The anti-automorphism read back inside `R_185`. -/
noncomputable def psi : R_185 →ₗ[ℚ] R_185 :=
  (MulOpposite.opLinearEquiv ℚ (M := R_185)).symm.toLinearMap.comp opHom.toLinearMap

theorem psi_apply (s : R_185) : psi s = unop (opHom s) := rfl

@[simp] theorem psi_one : psi 1 = 1 := by rw [psi_apply, map_one]; rfl
@[simp] theorem psi_e : psi e = 1 - e := by rw [psi_apply, opHom_e]; rfl
@[simp] theorem psi_x : psi x = x := by rw [psi_apply, opHom_x]; rfl
@[simp] theorem psi_y : psi y = z := by rw [psi_apply, opHom_y]; rfl
@[simp] theorem psi_z : psi z = y := by rw [psi_apply, opHom_z]; rfl

/-- `ψ` is an involution: it fixes `1, x` and swaps `e ↔ 1-e`, `y ↔ z`. -/
theorem psi_psi (s : R_185) : psi (psi s) = s := by
  induction mem_span5 s using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · rw [psi_one, psi_one]
    · rw [psi_e, map_sub, psi_one, psi_e]; abel
    · rw [psi_x, psi_x]
    · rw [psi_y, psi_z]
    · rw [psi_z, psi_y]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, map_smul, ha]

theorem opHom_bijective : Function.Bijective opHom := by
  constructor
  · intro a b hab
    have h : psi a = psi b := by rw [psi_apply, psi_apply, hab]
    rw [← psi_psi a, ← psi_psi b, h]
  · intro t
    refine ⟨psi (unop t), ?_⟩
    have h : psi (psi (unop t)) = unop t := psi_psi _
    rw [psi_apply] at h
    exact MulOpposite.unop_injective h

/-- **`RING_000185` is isomorphic to its opposite ring** (DART's `PROP_000162`). -/
noncomputable def opRingEquiv : R_185 ≃+* R_185ᵐᵒᵖ :=
  RingEquiv.ofBijective (opHom : R_185 →+* R_185ᵐᵒᵖ) opHom_bijective

/-- Every left-hand cell of a ring property transports to the right-hand cell for `R_185`. -/
theorem right_of_left {P : RingProperty} (h : P.left R_185) : P.right R_185 :=
  P.well_defined opRingEquiv h

end R_185

end DartLean
