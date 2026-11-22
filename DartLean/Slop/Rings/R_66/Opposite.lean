module

public import DartLean.Slop.Rings.R_66.Def
public import DartLean.RingProperty

@[expose] public section

namespace DartLean

/-! # `RING_000066` is isomorphic to its opposite

The first Weyl algebra carries the anti-automorphism `x ↦ y`, `y ↦ x`: reversing a product turns
`xy - yx` into `yx - xy` read backwards, i.e. back into `xy - yx`, so the defining relation is
preserved.  Concretely this is the algebra isomorphism `R_66.opEquiv : R_66 ≃ₐ[ℚ] R_66ᵐᵒᵖ`.

Consequence: for *every* `RingProperty P`, `P.left R_66 ↔ P.right R_66` — the two sides of a
chiral DART property agree on `RING_000066`, which is exactly what DART records (all of its
chiral cells for this ring have `left = right`). -/

namespace R_66

/-- Two algebra maps out of `R_66` agree as soon as they agree on the generators `x` and `y`. -/
theorem algHom_ext {B : Type*} [Ring B] [Algebra ℚ B] {f g : R_66 →ₐ[ℚ] B}
    (hx : f x = g x) (hy : f y = g y) : f = g := by
  have h : f.comp mk = g.comp mk := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i
    · exact hx
    · exact hy
  refine AlgHom.ext fun z => ?_
  obtain ⟨a, rfl⟩ := mk_surjective z
  exact congrArg (fun h : WeylFree →ₐ[ℚ] B => h a) h

/-- The free-algebra map behind the anti-automorphism: `x ↦ y`, `y ↦ x`. -/
noncomputable def opFree : WeylFree →ₐ[ℚ] R_66ᵐᵒᵖ :=
  FreeAlgebra.lift ℚ fun i => if i = 0 then MulOpposite.op y else MulOpposite.op x

@[simp] theorem opFree_X0 : opFree R_66.X0 = MulOpposite.op y := by
  simp [opFree, R_66.X0, FreeAlgebra.lift_ι_apply]

@[simp] theorem opFree_Y0 : opFree R_66.Y0 = MulOpposite.op x := by
  simp [opFree, R_66.Y0, FreeAlgebra.lift_ι_apply]

/-- The anti-automorphism `x ↦ y`, `y ↦ x` of `A₁(ℚ)`, packaged as an algebra map into the
opposite ring. -/
noncomputable def opHom : R_66 →ₐ[ℚ] R_66ᵐᵒᵖ :=
  RingQuot.liftAlgHom ℚ ⟨opFree, by
    rintro _ _ ⟨⟩
    rw [map_sub, map_mul, map_mul, opFree_X0, opFree_Y0, map_one,
      ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, rel]
    rfl⟩

@[simp] theorem opHom_mk (a : WeylFree) : opHom (mk a) = opFree a := by
  rw [opHom, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem opHom_x : opHom x = MulOpposite.op y := by rw [x, opHom_mk, opFree_X0]

@[simp] theorem opHom_y : opHom y = MulOpposite.op x := by rw [y, opHom_mk, opFree_Y0]

/-- The same anti-automorphism read in the other direction. -/
noncomputable def opInv : R_66ᵐᵒᵖ →ₐ[ℚ] R_66 where
  toFun a := (opHom a.unop).unop
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp
  commutes' r := by simp

@[simp] theorem opInv_apply (a : R_66ᵐᵒᵖ) : opInv a = (opHom a.unop).unop := rfl

theorem opInv_comp_opHom : opInv.comp opHom = AlgHom.id ℚ R_66 :=
  algHom_ext (by simp) (by simp)

theorem opHom_bijective : Function.Bijective opHom := by
  have h : ∀ w : R_66, (opHom (opHom w).unop).unop = w := fun w =>
    congrArg (fun f : R_66 →ₐ[ℚ] R_66 => f w) opInv_comp_opHom
  refine ⟨fun a b hab => ?_, fun a => ⟨(opHom a.unop).unop, ?_⟩⟩
  · rw [← h a, ← h b, hab]
  · exact MulOpposite.unop_injective (h a.unop)

/-- **`A₁(ℚ)` is isomorphic to its opposite ring.** -/
noncomputable def opEquiv : R_66 ≃ₐ[ℚ] R_66ᵐᵒᵖ := AlgEquiv.ofBijective opHom opHom_bijective

end R_66

/-- `R_66 ≃+* R_66ᵐᵒᵖ`, the ring-level form of the anti-automorphism `x ↔ y`. -/
noncomputable def R_66_ringEquivOp : R_66 ≃+* R_66ᵐᵒᵖ := R_66.opEquiv.toRingEquiv

/-- Every ring property holds on the left for `RING_000066` iff it holds on the right. -/
theorem R_66_left_iff_right (P : RingProperty) : P.left R_66 ↔ P.right R_66 :=
  ⟨fun h => P.well_defined R_66_ringEquivOp h,
   fun h => P.well_defined R_66_ringEquivOp.symm h⟩

end DartLean
