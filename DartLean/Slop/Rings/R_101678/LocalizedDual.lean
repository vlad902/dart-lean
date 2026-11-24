module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # Localizing a vector space along the powers of a module operator

Use the direct limit of its iterates. This suffices to detect the saturated
images of the Weyl-module maps without a division ring of differential operators.
-/

namespace DartLean.R_101678

namespace OperatorLimit

variable {A E : Type*} [Ring A] [Algebra ℚ A] [AddCommGroup E]
  [Module A E] [Module ℚ E] [IsScalarTower ℚ A E]

/-- The transition from stage `i` to stage `j` multiplies by `a ^ (j - i)`. -/
def transition (a : A) (i j : ℕ) (_ : i ≤ j) : E →ₗ[ℚ] E where
  toFun x := a ^ (j - i) • x
  map_add' _ _ := smul_add _ _ _
  map_smul' r x := by
    rw [← IsScalarTower.algebraMap_smul A r x, ← mul_smul,
      ← (Algebra.commutes r (a ^ (j - i))), mul_smul, IsScalarTower.algebraMap_smul]
    rfl

instance (a : A) : DirectedSystem (fun _ : ℕ ↦ E) (fun ⦃i j⦄ h ↦ transition (E := E) a i j h) where
  map_self i x := by simp [transition]
  map_map k j i hij hjk x := by
    change a ^ (k - j) • (a ^ (j - i) • x) = a ^ (k - i) • x
    rw [← mul_smul, ← pow_add, show k - j + (j - i) = k - i by omega]

/-- The direct limit of the rational vector space along successive powers of `a`. -/
abbrev Space (a : A) := Module.DirectLimit (fun _ : ℕ ↦ E) (transition (E := E) a)

noncomputable abbrev of (a : A) (i : ℕ) : E →ₗ[ℚ] Space (E := E) a :=
  Module.DirectLimit.of ℚ ℕ _ (transition (E := E) a) i

@[simp] theorem of_transition (a : A) {i j : ℕ} (h : i ≤ j) (x : E) :
    of a j (a ^ (j - i) • x) = of a i x :=
  Module.DirectLimit.of_f (hij := h)

/-- An `A`-linear endomorphism descends to the direct limit. -/
noncomputable def mapEnd (a : A) (f : Module.End A E) : Module.End ℚ (Space (E := E) a) :=
  Module.DirectLimit.map (fun _ ↦ f.restrictScalars ℚ) fun i j h ↦ by
    ext x
    exact map_smul f _ x

@[simp] theorem mapEnd_of (a : A) (f : Module.End A E) (i : ℕ) (x : E) :
    mapEnd a f (of a i x) = of a i (f x) :=
  Module.DirectLimit.map_apply_of ..

/-- The maps on the limit respect addition and composition. -/
noncomputable def mapEndHom (a : A) : Module.End A E →+* Module.End ℚ (Space (E := E) a) where
  toFun := mapEnd a
  map_zero' := by
    apply Module.DirectLimit.hom_ext
    intro i
    ext x
    simp
  map_one' := by
    apply Module.DirectLimit.hom_ext
    intro i
    ext x
    simp
  map_add' f g := by
    apply Module.DirectLimit.hom_ext
    intro i
    ext x
    simp
  map_mul' f g := by
    apply Module.DirectLimit.hom_ext
    intro i
    ext x
    simp

/-- Surjectivity after passing to the limit is exactly saturation of the image. -/
theorem mapEnd_surjective_iff (a : A) (f : Module.End A E) :
    Function.Surjective (mapEnd a f) ↔
      ∀ x : E, ∃ n : ℕ, ∃ z : E, f z = a ^ n • x := by
  constructor
  · intro h x
    obtain ⟨w, hw⟩ := h (of a 0 x)
    obtain ⟨i, z, rfl⟩ := Module.DirectLimit.exists_of w
    rw [mapEnd_of, ← of_transition a (Nat.zero_le i) x] at hw
    obtain ⟨j, hij, hj⟩ := Module.DirectLimit.exists_eq_of_of_eq hw
    change a ^ (j - i) • f z = a ^ (j - i) • (a ^ (i - 0) • x) at hj
    refine ⟨j, a ^ (j - i) • z, ?_⟩
    rw [map_smul, hj, ← mul_smul, ← pow_add, show j - i + (i - 0) = j by omega]
  · intro h w
    obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of w
    obtain ⟨n, z, hz⟩ := h x
    refine ⟨of a (i + n) z, ?_⟩
    rw [mapEnd_of, hz]
    simpa only [show i + n - i = n by omega] using of_transition a (Nat.le_add_right i n) x

/-- The linear dual sees the opposite endomorphism ring by precomposition. -/
noncomputable def dualAction (a : A) : (Module.End A E)ᵐᵒᵖ →+* Module.End ℚ (Module.Dual ℚ (Space (E := E) a)) where
  toFun f := (mapEnd a f.unop).dualMap
  map_zero' := by
    apply LinearMap.ext
    intro g
    apply LinearMap.ext
    intro x
    change g (mapEndHom a 0 x) = 0
    simp
  map_one' := by
    apply LinearMap.ext
    intro g
    apply LinearMap.ext
    intro x
    change g (mapEndHom a 1 x) = g x
    simp
  map_add' f g := by
    apply LinearMap.ext
    intro h
    apply LinearMap.ext
    intro x
    change h (mapEndHom a (f.unop + g.unop) x) =
      h (mapEndHom a f.unop x) + h (mapEndHom a g.unop x)
    simp
  map_mul' f g := by
    apply LinearMap.ext
    intro h
    apply LinearMap.ext
    intro x
    change h (mapEndHom a (g.unop * f.unop) x) =
      h (mapEndHom a g.unop (mapEndHom a f.unop x))
    simp

theorem dualAction_injective_iff (a : A) (f : (Module.End A E)ᵐᵒᵖ) :
    Function.Injective (dualAction a f) ↔ ∀ x : E, ∃ n : ℕ, ∃ z : E, f.unop z = a ^ n • x := by
  exact LinearMap.dualMap_injective_iff.trans (mapEnd_surjective_iff a f.unop)

/-- Lifting a map between the original modules to their limits. -/
noncomputable def mapLinear {F : Type*} [AddCommGroup F] [Module A F] [Module ℚ F]
    [IsScalarTower ℚ A F] (a : A) (f : E →ₗ[A] F) :
    Space (E := E) a →ₗ[ℚ] Space (E := F) a :=
  Module.DirectLimit.map (fun _ ↦ f.restrictScalars ℚ) fun i j h ↦ by
    ext x
    exact map_smul f _ x

@[simp] theorem mapLinear_of {F : Type*} [AddCommGroup F] [Module A F] [Module ℚ F]
    [IsScalarTower ℚ A F] (a : A) (f : E →ₗ[A] F) (i : ℕ) (x : E) :
    mapLinear a f (of a i x) = of a i (f x) :=
  Module.DirectLimit.map_apply_of ..

/-- Pair two linear functionals to obtain one on the limit of the product. -/
noncomputable def pairDual (a : A) (p : Module.Dual ℚ (Space (E := E) a) ×
    Module.Dual ℚ (Space (E := E) a)) : Module.Dual ℚ (Space (E := E × E) a) :=
  Module.DirectLimit.lift ℚ ℕ _ _ (fun i ↦
    (p.1.comp (of a i)).comp (LinearMap.fst ℚ E E) +
      (p.2.comp (of a i)).comp (LinearMap.snd ℚ E E)) fun i j h x ↦ by
    change p.1 (of a j (a ^ (j - i) • x.1)) + p.2 (of a j (a ^ (j - i) • x.2)) =
      p.1 (of a i x.1) + p.2 (of a i x.2)
    rw [of_transition a h, of_transition a h]

@[simp] theorem pairDual_of (a : A) (p : Module.Dual ℚ (Space (E := E) a) ×
    Module.Dual ℚ (Space (E := E) a)) (i : ℕ) (x : E × E) :
    pairDual a p (of a i x) = p.1 (of a i x.1) + p.2 (of a i x.2) :=
  Module.DirectLimit.lift_of ..

/-- The product of two localized duals is the dual of the localized product. -/
noncomputable def pairDualEquiv (a : A) : (Module.Dual ℚ (Space (E := E) a) ×
    Module.Dual ℚ (Space (E := E) a)) ≃ Module.Dual ℚ (Space (E := E × E) a) where
  toFun := pairDual a
  invFun f := (f.comp (mapLinear a (LinearMap.inl A E E)),
    f.comp (mapLinear a (LinearMap.inr A E E)))
  left_inv p := by
    apply Prod.ext <;> apply Module.DirectLimit.hom_ext <;> intro i <;> apply LinearMap.ext <;> intro x
    · change pairDual a p (mapLinear a (LinearMap.inl A E E) (of a i x)) = p.1 (of a i x)
      simp
    · change pairDual a p (mapLinear a (LinearMap.inr A E E) (of a i x)) = p.2 (of a i x)
      simp
  right_inv f := by
    apply Module.DirectLimit.hom_ext
    intro i
    apply LinearMap.ext
    intro x
    change pairDual a (f.comp (mapLinear a (LinearMap.inl A E E)),
      f.comp (mapLinear a (LinearMap.inr A E E))) (of a i x) = f (of a i x)
    simp only [pairDual_of, LinearMap.comp_apply, mapLinear_of, ← map_add]
    congr 2
    ext <;> simp

end OperatorLimit
end DartLean.R_101678
