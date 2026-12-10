module

public import DartLean.Slop.OreExtension.DifferentialPolynomialCommField
public import DartLean.Slop.Polynomial.RatFuncCountable
public import DartLean.Slop.Rings.R_28.Def
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

namespace DartLean

universe u

-- Same canonical `ℤ`-algebra structure as in `R_28/Def.lean`.
attribute [local instance 2000] Ring.toIntAlgebra

/-! # Witness members `W1 = (ℚ(t), d/dt)` and `WR = (ℝ(t), d/dt)` of the `R_28` family -/

namespace R_28

/-- `d/dt` on `K[t]`. -/
noncomputable def polyDerivK (K : Type) [CommRing K] : Derivation ℤ (_root_.Polynomial K) (_root_.Polynomial K) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap (_root_.Polynomial.derivative (R := K)).toAddMonoidHom) fun a b => by
    change _root_.Polynomial.derivative (a * b) = a • _root_.Polynomial.derivative b + b • _root_.Polynomial.derivative a
    rw [_root_.Polynomial.derivative_mul]
    simp only [smul_eq_mul]
    ring

theorem polyDerivK_X (K : Type) [CommRing K] : polyDerivK K _root_.Polynomial.X = 1 := by
  change _root_.Polynomial.derivative (_root_.Polynomial.X : _root_.Polynomial K) = 1
  simp

/-- `d/dt` on `K(t)`. -/
noncomputable def ratRingDerivK (K : Type) [Field K] : RingDerivation (RatFunc K) :=
  RingDerivation.ofDerivation
    (derivLocalization (polyDerivK K) (nonZeroDivisors (_root_.Polynomial K)) (RatFunc K))

theorem ratRingDerivK_X (K : Type) [Field K] : ratRingDerivK K (RatFunc.X : RatFunc K) = 1 := by
  rw [ratRingDerivK, RingDerivation.ofDerivation_apply, ← RatFunc.algebraMap_X,
    derivLocalization_algebraMap, polyDerivK_X, map_one]

/-- `K(t)` placed in `Type u`. -/
abbrev WitK (K : Type) [Field K] : Type u := ULift.{u} (RatFunc K)

instance (K : Type) [Field K] [CharZero K] : CharZero (WitK.{u} K) :=
  (ULift.ringEquiv : WitK.{u} K ≃+* RatFunc K).toRingHom.charZero

/-- `d/dt` on `K(t)` in `Type u`. -/
noncomputable def witDerivK (K : Type) [Field K] : RingDerivation (WitK.{u} K) :=
  (ratRingDerivK K).congr (ULift.ringEquiv (R := RatFunc K)).symm

theorem not_isInner_witDerivK (K : Type) [Field K] : ¬ (witDerivK.{u} K).IsInner := by
  refine RingDerivation.not_isInner_of_apply_ne_zero (a := ULift.up RatFunc.X) ?_
  rw [witDerivK, RingDerivation.congr_apply, RingEquiv.symm_symm,
    show ULift.ringEquiv (ULift.up (RatFunc.X : RatFunc K)) = RatFunc.X from rfl,
    ratRingDerivK_X, map_one]
  exact one_ne_zero

/-- **WR** `= (ℝ(t), d/dt)`. -/
noncomputable def paramWR : R_28.Param.{u} where
  k := WitK.{u} ℝ
  d := witDerivK.{u} ℝ
  not_inner := not_isInner_witDerivK.{u} ℝ
  dSimple := dSimple_of_isSimpleRing _

/-- **W1** `= (ℚ(t), d/dt)`, the witness of `Param.nonempty`. -/
noncomputable def paramW1 : R_28.Param.{u} where
  k := Wit.{u}
  d := witDeriv.{u}
  not_inner := not_isInner_witDeriv.{u}
  dSimple := dSimple_of_isSimpleRing _

end R_28

theorem P_163_R_28_paramW1 : P_163 (R_28 R_28.paramW1.{u}) :=
  DiffPoly.P_163 (k := R_28.Wit.{u}) R_28.witDeriv.{u}

theorem P_65_left_R_28_paramW1 : P_65.left (R_28 R_28.paramW1.{u}) :=
  DiffPoly.P_65_left (k := R_28.Wit.{u}) R_28.witDeriv.{u}

theorem P_65_right_R_28_paramW1 : P_65.right (R_28 R_28.paramW1.{u}) :=
  DiffPoly.P_65_right (k := R_28.Wit.{u}) R_28.witDeriv.{u}

theorem P_149_R_28_paramW1 : P_149 (R_28 R_28.paramW1.{u}) := by
  have : Countable (RatFunc ℚ) := countable_ratFunc_rat
  have : Countable R_28.Wit.{u} := inferInstanceAs (Countable (ULift (RatFunc ℚ)))
  exact DiffPoly.countable (k := R_28.Wit.{u}) R_28.witDeriv.{u}

/-- `ℝ(t)[x; d/dt]` is uncountable. -/
theorem not_P_149_R_28_paramWR : ¬ P_149 (R_28 R_28.paramWR.{u}) := fun h => by
  have hc : Countable (R_28 R_28.paramWR.{u}) := h
  let e : ℝ → R_28 R_28.paramWR.{u} := fun r =>
    R_28.C R_28.paramWR (ULift.up (algebraMap ℝ (RatFunc ℝ) r))
  have he : Function.Injective e := fun a b hab =>
    (algebraMap ℝ (RatFunc ℝ)).injective (ULift.up_injective (R_28.C_injective _ hab))
  have : Countable ℝ := he.countable
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr this)

theorem not_forall_P_149_R_28 : ¬ ∀ prm : R_28.Param.{u}, P_149 (R_28 prm) :=
  fun h => not_P_149_R_28_paramWR (h _)

theorem not_forall_not_P_149_R_28 : ¬ ∀ prm : R_28.Param.{u}, ¬ P_149 (R_28 prm) :=
  fun h => h _ P_149_R_28_paramW1

end DartLean
