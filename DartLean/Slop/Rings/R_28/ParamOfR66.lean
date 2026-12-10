module

public import DartLean.Slop.Rings.R_28.Def
public import DartLean.Slop.OreExtension.DiffPolyLift
public import DartLean.Slop.OreExtension.WeylAlgebraField
public import DartLean.Slop.Rings.R_66.Properties
public import DartLean.Slop.Rings.R_66.P_27
public import DartLean.Slop.Rings.R_66.P_70
public import Mathlib.Algebra.Algebra.Hom.Rat

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000066` (the Weyl algebra `A₁(ℚ)`) is a member of the `RING_000028` family

DaRT lists `RING_000066` as a specialization of `RING_000028`.  The member is `k = ℚ[t]`,
`d = d/dt` (`R_28.paramOfR66`): `ℚ[t]` is a `ℚ`-algebra, `d/dt` is non-inner (`ℚ[t]` is
commutative and `d/dt ≠ 0`), and `ℚ[t]` is `d/dt`-simple (`WeylK.dq_stable`: a nonzero
`d/dt`-stable ideal contains a nonzero constant).  Note that `ℚ[t]` is **not** simple, so this
member only exists for DaRT's current, wider description of `RING_000028`.

`R_28.equivR66 : R_28 R_28.paramOfR66 ≃+* R_66` sends `t ↦ y` and `x ↦ x` (DaRT's presentation
`xy − yx = 1` of `R_66` is the relation `x t = t x + 1` of `ℚ[t][x; d/dt]`).  R_66's facts then
transfer: this member is not a left principal ideal ring (`P_66`), while W1 (`ℚ(t)[x; d/dt]`) is a
PID. -/

namespace R_28

/-- The member `(ℚ[t], d/dt)` of the `R_28` family. -/
noncomputable def paramOfR66 : R_28.Param.{0} where
  k := ℚ[X]
  algebra := inferInstance
  d := WeylK.dq ℚ
  not_inner := RingDerivation.not_isInner_of_apply_ne_zero (a := Polynomial.X)
    (by rw [WeylK.dq_apply, derivative_X]; exact one_ne_zero)
  dSimple I hI := by
    rcases eq_or_ne I ⊥ with h | h
    · exact Or.inl h
    · right
      have hJ : I.asIdeal ≠ ⊥ := fun hc => h (by
        ext a
        rw [TwoSidedIdeal.mem_bot, ← TwoSidedIdeal.mem_asIdeal, hc, Ideal.mem_bot])
      have htop := WeylK.dq_stable ℚ I.asIdeal hJ fun a ha => by
        rw [TwoSidedIdeal.mem_asIdeal] at ha ⊢
        exact hI a ha
      rw [← TwoSidedIdeal.one_mem_iff, ← TwoSidedIdeal.mem_asIdeal, htop]
      exact Submodule.mem_top

/-- The relation `x · p(y) = p(y) · x + p'(y)` in `R_66`. -/
theorem R66_x_mul_aeval (p : ℚ[X]) :
    R_66.x * aeval R_66.y p = aeval R_66.y p * R_66.x + aeval R_66.y (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, hp, hq]
    abel
  | monomial n c =>
    rw [derivative_monomial, aeval_monomial, aeval_monomial, ← mul_assoc,
      ← Algebra.commutes c R_66.x, mul_assoc]
    cases n with
    | zero => simp
    | succ i =>
      rw [R_66.x_mul_y_pow_succ, Nat.add_sub_cancel, mul_add, Algebra.smul_def, map_mul,
        ← mul_assoc, ← mul_assoc]

/-- `ℚ[t][x; d/dt] → R_66`: `t ↦ y`, `x ↦ x`. -/
noncomputable def toR66 : DiffPoly (WeylK.dq ℚ) →+* R_66 :=
  DiffPoly.lift (d := WeylK.dq ℚ) (aeval R_66.y).toRingHom R_66.x fun a => by
    rw [WeylK.dq_apply]; exact R66_x_mul_aeval a

/-- The `ℚ`-algebra structure on `ℚ[t][x; d/dt]` through the constants. -/
noncomputable local instance : Algebra ℚ (DiffPoly (WeylK.dq ℚ)) :=
  ratAlgebra ((DiffPoly.C (WeylK.dq ℚ)).comp (algebraMap ℚ ℚ[X]))

/-- The constants of `ℚ[t][x; d/dt]`, as a `ℚ`-algebra map. -/
noncomputable abbrev Calg : ℚ[X] →ₐ[ℚ] DiffPoly (WeylK.dq ℚ) :=
  { DiffPoly.C (WeylK.dq ℚ) with commutes' := fun _ => rfl }

theorem ofR66_rel : (FreeAlgebra.lift ℚ fun i : Fin 2 => if i = 0 then DiffPoly.X (WeylK.dq ℚ)
    else DiffPoly.C (WeylK.dq ℚ) Polynomial.X) (R_66.X0 * R_66.Y0 - R_66.Y0 * R_66.X0) = 1 := by
  rw [map_sub, map_mul, map_mul, R_66.X0, R_66.Y0, FreeAlgebra.lift_ι_apply,
    FreeAlgebra.lift_ι_apply]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [DiffPoly.X_mul_C, WeylK.dq_apply, derivative_X, map_one, add_sub_cancel_left]

/-- `R_66 → ℚ[t][x; d/dt]`: `x ↦ x`, `y ↦ t`. -/
noncomputable def ofR66 : R_66 →ₐ[ℚ] DiffPoly (WeylK.dq ℚ) :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ fun i : Fin 2 => if i = 0 then
      DiffPoly.X (WeylK.dq ℚ) else DiffPoly.C (WeylK.dq ℚ) Polynomial.X, by
    rintro _ _ ⟨⟩
    rw [ofR66_rel, map_one]⟩

theorem ofR66_x : ofR66 R_66.x = DiffPoly.X (WeylK.dq ℚ) := by
  rw [ofR66, R_66.x, R_66.mk, RingQuot.liftAlgHom_mkAlgHom_apply, R_66.X0,
    FreeAlgebra.lift_ι_apply, ite_eq_left rfl]

theorem ofR66_y : ofR66 R_66.y = DiffPoly.C (WeylK.dq ℚ) Polynomial.X := by
  rw [ofR66, R_66.y, R_66.mk, RingQuot.liftAlgHom_mkAlgHom_apply, R_66.Y0,
    FreeAlgebra.lift_ι_apply, ite_eq_right (by decide)]

theorem ofR66_toR66 (f : DiffPoly (WeylK.dq ℚ)) : ofR66 (toR66 f) = f := by
  have h : (ofR66.toRingHom.comp toR66 : DiffPoly (WeylK.dq ℚ) →+* _) = RingHom.id _ := by
    refine DiffPoly.ringHom_ext (fun p => ?_) ?_
    · change ofR66 (toR66 (DiffPoly.C _ p)) = DiffPoly.C _ p
      rw [toR66, DiffPoly.lift_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← aeval_algHom_apply, ofR66_y]
      change aeval (Calg Polynomial.X) p = Calg p
      rw [aeval_algHom_apply, aeval_X_left_apply]
    · change ofR66 (toR66 (DiffPoly.X _)) = DiffPoly.X _
      rw [toR66, DiffPoly.lift_X, ofR66_x]
  exact congrArg (fun φ : DiffPoly (WeylK.dq ℚ) →+* _ => φ f) h

theorem toR66_ofR66 (a : R_66) : toR66 (ofR66 a) = a := by
  have h : (toR66.comp ofR66.toRingHom).toRatAlgHom = AlgHom.id ℚ R_66 := by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun i => ?_))
    fin_cases i
    · change toR66 (ofR66 (R_66.mk R_66.X0)) = R_66.mk R_66.X0
      rw [← R_66.x, ofR66_x, toR66, DiffPoly.lift_X]
    · change toR66 (ofR66 (R_66.mk R_66.Y0)) = R_66.mk R_66.Y0
      rw [← R_66.y, ofR66_y, toR66, DiffPoly.lift_C]
      simp
  exact congrArg (fun φ : R_66 →ₐ[ℚ] R_66 => φ a) h

/-- **`R_28 paramOfR66 ≃+* R_66`**: `ℚ[t][x; d/dt]` is the first Weyl algebra. -/
noncomputable def equivR66 : R_28 paramOfR66 ≃+* R_66 :=
  RingEquiv.ofRingHom toR66 ofR66.toRingHom (RingHom.ext fun a => toR66_ofR66 a)
    (RingHom.ext fun f => ofR66_toR66 f)

end R_28

theorem P_3_R_28_paramOfR66 : P_3 (R_28 R_28.paramOfR66) :=
  P_3.well_defined R_28.equivR66.symm P_3_R_66

theorem not_P_66_left_R_28_paramOfR66 : ¬ P_66.left (R_28 R_28.paramOfR66) := fun h =>
  not_P_66_left_R_66 (P_66.well_defined R_28.equivR66 h)

theorem not_P_27_R_28_paramOfR66 : ¬ P_27 (R_28 R_28.paramOfR66) := fun h =>
  not_P_27_R_66 (P_27.well_defined R_28.equivR66 h)

theorem P_70_left_R_28_paramOfR66 : P_70.left (R_28 R_28.paramOfR66) :=
  P_70.well_defined R_28.equivR66.symm P_70_left_R_66

theorem P_70_right_R_28_paramOfR66 : P_70.right (R_28 R_28.paramOfR66) :=
  P_70.well_defined (RingEquiv.op R_28.equivR66.symm) P_70_right_R_66

end DartLean
