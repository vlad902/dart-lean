module

public import DartLean.Slop.Rings.R_101678.Saturation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Module.Torsion.Prod

@[expose] public section

/-! # The presentation bimodule and its matrix action

The left action of the opposite endomorphism ring is by precomposition. The
polynomial variable acts on the right by postcomposition with the endomorphism
presenting the quotient Weyl module.
-/

namespace DartLean.R_101678.WeylIdeal

open MulOpposite Polynomial

instance {N : Type*} [AddCommGroup N] [Module R_66 N] : Module B (I →ₗ[R_66] N) where
  smul b f := f.comp b.unop
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ f := LinearMap.ext fun _ => f.map_add _ _
  zero_smul f := LinearMap.ext fun _ => f.map_zero

@[simp] theorem precomp_smul {N : Type*} [AddCommGroup N] [Module R_66 N]
    (b : B) (f : I →ₗ[R_66] N) : b • f = f.comp b.unop := rfl

abbrev P := I →ₗ[R_66] E

noncomputable instance : Module ℚ[X]ᵐᵒᵖ P where
  smul p f := (aeval presentationH p.unop : Module.End R_66 E).comp f
  one_smul f := by
    change (aeval presentationH 1 : Module.End R_66 E).comp f = f
    rw [map_one]
    rfl
  mul_smul p q f := by
    change (aeval presentationH (q.unop * p.unop) : Module.End R_66 E).comp f =
      (aeval presentationH p.unop : Module.End R_66 E).comp
        ((aeval presentationH q.unop : Module.End R_66 E).comp f)
    rw [mul_comm, map_mul]
    rfl
  smul_zero p := by
    change (aeval presentationH p.unop : Module.End R_66 E).comp 0 = 0
    simp
  smul_add p f g := LinearMap.ext fun _ => (aeval presentationH p.unop : Module.End R_66 E).map_add _ _
  add_smul p q f := by
    change (aeval presentationH (p.unop + q.unop) : Module.End R_66 E).comp f = _
    rw [map_add]
    rfl
  zero_smul f := by
    change (aeval presentationH 0 : Module.End R_66 E).comp f = 0
    simp

noncomputable instance : SMulCommClass B ℚ[X]ᵐᵒᵖ P where
  smul_comm _ _ _ := rfl

theorem polynomial_smul (q : ℚ[X]) (f : P) :
    op q • f = (aeval presentationH q : Module.End R_66 E).comp f := rfl

@[simp] theorem x_pow_smul (n : ℕ) (f : P) :
    op ((X : ℚ[X]) ^ n) • f = (presentationH ^ n).comp f := by
  rw [polynomial_smul, map_pow, aeval_X]

theorem x_smul_injective : Function.Injective (fun f : P => op (X : ℚ[X]) • f) := by
  intro f g he
  apply LinearMap.ext
  intro i
  apply presentationH_injective
  simpa only [polynomial_smul, aeval_X, LinearMap.comp_apply] using LinearMap.congr_fun he i

theorem x_not_surjective : ¬ Function.Surjective (fun f : P => op (X : ℚ[X]) • f) := by
  intro hs
  have hne : iSurj ≠ 0 := by
    intro he
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    obtain ⟨i, rfl⟩ := iSurj_surjective s
    exact hs (LinearMap.congr_fun he i)
  obtain ⟨f, hf⟩ := presentationHom_surjective iSurj
  obtain ⟨g, hg⟩ := hs f
  have hr : f ∈ LinearMap.range (LinearMap.compRight (M := I) ℤ presentationH) := by
    refine ⟨g, ?_⟩
    change presentationH.comp g = f
    simpa only [polynomial_smul, aeval_X] using hg
  rw [presentationHom_exact] at hr
  exact hne (hf.symm.trans (LinearMap.mem_ker.mp hr))

/-- The matrix of opposite endomorphisms acts on the right of a row of vectors. -/
def matrixEndEquiv : Matrix (Fin 2) (Fin 2) B ≃+* (Module.End R_66 E)ᵐᵒᵖ :=
  RingEquiv.mopMatrix.trans
    ((endVecRingEquivMatrixEnd (Fin 2) R_66 I).symm.trans
      (LinearEquiv.finTwoArrow R_66 I).conjRingEquiv).op

theorem matrixEndEquiv_apply (G : Matrix (Fin 2) (Fin 2) B) (v w : I) :
    (matrixEndEquiv G).unop (v, w) =
      ((G 0 0).unop v + (G 1 0).unop w, (G 0 1).unop v + (G 1 1).unop w) := by
  change ((∑ j : Fin 2, (G j 0).unop (![v, w] j)),
    (∑ j : Fin 2, (G j 1).unop (![v, w] j))) = _
  simp [Fin.sum_univ_two]

/-- A column of maps out of the ideal is a single map out of the doubled ideal. -/
def columnEquiv {N : Type*} [AddCommGroup N] [Module R_66 N] :
    (Fin 2 → I →ₗ[R_66] N) ≃+ (E →ₗ[R_66] N) where
  toFun f := (f 0).coprod (f 1)
  invFun f := ![f.comp (LinearMap.inl R_66 I I), f.comp (LinearMap.inr R_66 I I)]
  left_inv f := by
    funext j
    fin_cases j <;> simp
  right_inv f := by
    apply LinearMap.ext
    rintro ⟨r, s⟩
    change f (r, 0) + f (0, s) = f (r, s)
    rw [← map_add]
    simp
  map_add' f g := by apply LinearMap.ext; intro j; simp [LinearMap.coprod_apply]; abel

@[simp] theorem columnEquiv_apply {N : Type*} [AddCommGroup N] [Module R_66 N]
    (f : Fin 2 → I →ₗ[R_66] N) (z : E) :
    (columnEquiv f) z = f 0 z.1 + f 1 z.2 :=
  rfl

theorem columnEquiv_action {N : Type*} [AddCommGroup N] [Module R_66 N]
    (G : Matrix (Fin 2) (Fin 2) B) (f : Fin 2 → I →ₗ[R_66] N) :
    columnEquiv (fun j => ∑ k, G j k • f k) =
      (columnEquiv f).comp (matrixEndEquiv G).unop := by
  apply LinearMap.ext
  rintro ⟨v, w⟩
  simp [matrixEndEquiv_apply, Fin.sum_univ_two]
  abel

/-- A matrix with saturated image acts injectively on columns with torsion-free target. -/
theorem column_action_injective {N : Type*} [AddCommGroup N] [Module R_66 N]
    [Module.IsTorsionFree R_66 N] {G : Matrix (Fin 2) (Fin 2) B}
    (hG : Good (matrixEndEquiv G).unop) :
    Function.Injective (fun f : Fin 2 → I →ₗ[R_66] N => fun j => ∑ k, G j k • f k) := by
  intro f g he
  apply columnEquiv.injective
  apply good_precompose_injective hG
  simpa only [columnEquiv_action] using congrArg columnEquiv he

theorem matrix_regular {G : Matrix (Fin 2) (Fin 2) B} (hG : Good (matrixEndEquiv G).unop) :
    IsRegular G := by
  have h := good_regular hG
  constructor
  · intro x y he
    apply matrixEndEquiv.injective
    apply h.left
    simpa only [map_mul, op_unop] using congrArg matrixEndEquiv he
  · intro x y he
    apply matrixEndEquiv.injective
    apply h.right
    simpa only [map_mul, op_unop] using congrArg matrixEndEquiv he

theorem matrix_good_one :
    Good (matrixEndEquiv (1 : Matrix (Fin 2) (Fin 2) B)).unop := by
  rw [map_one, MulOpposite.unop_one]
  exact good_id

theorem matrix_good_mul {G H : Matrix (Fin 2) (Fin 2) B}
    (hG : Good (matrixEndEquiv G).unop) (hH : Good (matrixEndEquiv H).unop) :
    Good (matrixEndEquiv (G * H)).unop := by
  rw [map_mul, MulOpposite.unop_mul]
  exact good_comp hH hG

theorem matrix_good_transporter {G : Matrix (Fin 2) (Fin 2) B}
    (hG : Good (matrixEndEquiv G).unop) (A₀ : Matrix (Fin 2) (Fin 2) B) :
    ∃ G' A' : Matrix (Fin 2) (Fin 2) B, Good (matrixEndEquiv G').unop ∧
      G' * A₀ = A' * G := by
  obtain ⟨g, f, hg, he⟩ := good_transporter hG (matrixEndEquiv A₀).unop
  refine ⟨matrixEndEquiv.symm (op g), matrixEndEquiv.symm (op f), ?_, ?_⟩
  · simpa using hg
  · apply matrixEndEquiv.injective
    apply MulOpposite.unop_injective
    simpa only [map_mul, RingEquiv.apply_symm_apply, MulOpposite.unop_mul,
      MulOpposite.unop_op, Module.End.mul_eq_comp] using he

theorem presentation_column_action_injective {G : Matrix (Fin 2) (Fin 2) B}
    (hG : Good (matrixEndEquiv G).unop) :
    Function.Injective (fun f : Fin 2 → P => fun j => ∑ k, G j k • f k) :=
  column_action_injective hG

private theorem columnEquiv_x_pow (m : ℕ) (f : Fin 2 → P) :
    columnEquiv (fun i => op ((X : ℚ[X]) ^ m) • f i) =
      (presentationH ^ m).comp (columnEquiv f) := by
  apply LinearMap.ext
  rintro ⟨v, w⟩
  simp only [columnEquiv_apply, x_pow_smul, LinearMap.comp_apply, map_add]

/-- A saturated left multiplier makes both presentation columns divisible by a fixed power
of the right polynomial variable. -/
theorem presentation_matrix_clear (m : ℕ) (f : Fin 2 → Fin 2 → P) :
    ∃ C : Matrix (Fin 2) (Fin 2) B, Good (matrixEndEquiv C).unop ∧
      ∃ g : Fin 2 → Fin 2 → P, ∀ i j, (∑ k, C i k • f k j) = op ((X : ℚ[X]) ^ m) • g i j := by
  let col (j : Fin 2) : Module.End R_66 E := columnEquiv (fun i => f i j)
  obtain ⟨C₁, g₁, hC₁, hg₁⟩ := good_clear_power m (col 0)
  obtain ⟨C₂, g₂, hC₂, hg₂⟩ := good_clear_power m ((col 1).comp C₁)
  let C := matrixEndEquiv.symm (op (C₁.comp C₂))
  have hCeq : (matrixEndEquiv C).unop = C₁.comp C₂ := by simp [C]
  let G : Fin 2 → Module.End R_66 E := ![g₁.comp C₂, g₂]
  have hG (j : Fin 2) : (col j).comp (C₁.comp C₂) = (presentationH ^ m).comp (G j) := by
    fin_cases j
    · change ((col 0).comp C₁).comp C₂ = (presentationH ^ m).comp (g₁.comp C₂)
      rw [hg₁]
      rfl
    · exact hg₂
  let g (i j : Fin 2) : P := columnEquiv.symm (G j) i
  refine ⟨C, hCeq ▸ good_comp hC₁ hC₂, g, ?_⟩
  intro i j
  have he : (fun i => ∑ k, C i k • f k j) = fun i => op ((X : ℚ[X]) ^ m) • g i j := by
    apply columnEquiv.injective
    rw [columnEquiv_action, columnEquiv_x_pow, hCeq]
    simpa [col, g] using hG j
  exact congrFun he i

end DartLean.R_101678.WeylIdeal
