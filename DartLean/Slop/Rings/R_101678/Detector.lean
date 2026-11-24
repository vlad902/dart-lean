module

public import DartLean.Slop.Rings.R_101678.LocalizedDual
public import DartLean.Slop.Rings.R_101678.UpperModules

@[expose] public section

/-! # The dual module detecting upper denominators

On the localized dual, the polynomial variable acts as the identity.
An upper scalar acts injectively exactly when its Weyl-module image
contains some `(y - 1)`-power multiple of each vector.
-/

namespace DartLean.R_101678

open WeylIdeal MulOpposite Polynomial

/-- The dual of the vector-space localization of the Weyl ideal. -/
abbrev Detector := Module.Dual ℚ (OperatorLimit.Space (E := I) a)

noncomputable instance : Module B Detector :=
  Module.compHom Detector (OperatorLimit.dualAction (E := I) a)

noncomputable def detectorEvalOne : ℚ[X]ᵐᵒᵖ →+* ℚ where
  toFun t := t.unop.eval 1
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp [eval_mul, mul_comm]
  map_add' x y := by simp [eval_add]

noncomputable instance : Module ℚ[X]ᵐᵒᵖ Detector := Module.compHom Detector detectorEvalOne

noncomputable instance : SMulCommClass B ℚ[X]ᵐᵒᵖ Detector where
  smul_comm b t d := map_smul (OperatorLimit.dualAction (E := I) a b) (detectorEvalOne t) d

/-- Read a detector as a linear functional. -/
def Detector.val (d : Detector) : Module.Dual ℚ (OperatorLimit.Space (E := I) a) := d

theorem Detector.val_injective : Function.Injective Detector.val := fun _ _ h ↦ h

@[simp] theorem Detector.val_smul (b : B) (d : Detector)
    (i : ℕ) (x : I) :
    (b • d).val (OperatorLimit.of a i x) =
      d.val (OperatorLimit.of a i (b.unop x)) := by
  change d.val (OperatorLimit.mapEnd a b.unop (OperatorLimit.of a i x)) = _
  rw [OperatorLimit.mapEnd_of]

@[simp] theorem Detector.x_smul (d : Detector) : op (X : ℚ[X]) • d = d := by
  change detectorEvalOne (op (X : ℚ[X])) • d = d
  rw [show detectorEvalOne (op (X : ℚ[X])) = 1 by simp [detectorEvalOne], one_smul]

theorem Detector.injective_iff (b : B) :
    Function.Injective (fun d : Detector ↦ b • d) ↔
      ∀ x : I, ∃ n : ℕ, ∃ z : I, b.unop z = a ^ n • x :=
  OperatorLimit.dualAction_injective_iff a b

/-- A detector column is a functional on the localized doubled ideal. -/
noncomputable def Detector.columnEquiv :
    (Fin 2 → Detector) ≃ Module.Dual ℚ (OperatorLimit.Space (E := E) a) :=
  (LinearEquiv.finTwoArrow ℚ Detector).toEquiv.trans (OperatorLimit.pairDualEquiv a)

@[simp] theorem Detector.columnEquiv_of (d : Fin 2 → Detector) (i : ℕ) (x : E) :
    Detector.columnEquiv d (OperatorLimit.of a i x) =
      (d 0).val (OperatorLimit.of a i x.1) + (d 1).val (OperatorLimit.of a i x.2) :=
  OperatorLimit.pairDual_of a (d 0, d 1) i x

theorem Detector.columnEquiv_action (G : Matrix (Fin 2) (Fin 2) B) (d : Fin 2 → Detector) :
    Detector.columnEquiv (fun j ↦ ∑ k, G j k • d k) =
      OperatorLimit.dualAction a (WeylIdeal.matrixEndEquiv G) (Detector.columnEquiv d) := by
  apply Module.DirectLimit.hom_ext
  intro i
  apply LinearMap.ext
  rintro ⟨v, w⟩
  change Detector.columnEquiv (fun j ↦ ∑ k, G j k • d k) (OperatorLimit.of a i (v,w)) =
    Detector.columnEquiv d (OperatorLimit.mapEnd a (WeylIdeal.matrixEndEquiv G).unop
      (OperatorLimit.of a i (v,w)))
  simp only [OperatorLimit.mapEnd_of, Detector.columnEquiv_of, WeylIdeal.matrixEndEquiv_apply,
    Fin.sum_univ_two, map_add]
  change (G 0 0 • d 0).val (OperatorLimit.of a i v) +
      (G 0 1 • d 1).val (OperatorLimit.of a i v) +
      ((G 1 0 • d 0).val (OperatorLimit.of a i w) +
        (G 1 1 • d 1).val (OperatorLimit.of a i w)) = _
  simp only [Detector.val_smul]
  abel

theorem Detector.column_injective_iff (G : Matrix (Fin 2) (Fin 2) B) :
    Function.Injective (fun d : Fin 2 → Detector ↦ fun j ↦ ∑ k, G j k • d k) ↔
      Good (WeylIdeal.matrixEndEquiv G).unop := by
  rw [show Good (WeylIdeal.matrixEndEquiv G).unop ↔
      ∀ x : E, ∃ n : ℕ, ∃ z : E, (WeylIdeal.matrixEndEquiv G).unop z = a ^ n • x from Iff.rfl,
    ← OperatorLimit.dualAction_injective_iff]
  constructor
  · intro h d e he
    apply Detector.columnEquiv.symm.injective
    apply h
    apply Detector.columnEquiv.injective
    simpa only [Detector.columnEquiv_action, Equiv.apply_symm_apply] using he
  · intro h d e he
    apply Detector.columnEquiv.injective
    apply h
    simpa only [Detector.columnEquiv_action] using congrArg Detector.columnEquiv he

end DartLean.R_101678
