module

public import DartLean.Slop.FreeField.Interface
public import DartLean.Slop.FreeAlgebra.FreeFieldInvolution

@[expose] public section

/-! # Universal fields of fractions and opposite rings

If `ι : R →+* K` is a universal field of fractions (`IsUniversalFieldOfFractions`), then so is
`ι.op : Rᵐᵒᵖ →+* Kᵐᵒᵖ` (`IsUniversalFieldOfFractions.op`), and so is `ι ∘ e` for any ring
isomorphism `e : R' ≃+* R` (`IsUniversalFieldOfFractions.comp_ringEquiv`).

The only input is that transposing and passing to opposite coefficients preserves full matrices
and invertible matrices (`isFull_transpose_map_op`, `isUnit_of_isUnit_transpose_map_unop`, …): a
factorization `A = P * Q` through `r < n` over `R` becomes `(Aᵒᵖ)ᵀ = (Qᵒᵖ)ᵀ * (Pᵒᵖ)ᵀ` over `Rᵐᵒᵖ`.
Mathlib's `Matrix.transposeRingEquiv` needs a commutative ring, so these are proved directly
(the `op` direction for units is `isUnit_transpose_op`, `DartLean/Slop/FreeAlgebra/FreeFieldInvolution.lean`). -/

namespace DartLean.FreeField

open Matrix MulOpposite

section Transpose

variable {T : Type*} [Ring T]

theorem transpose_map_unop_mul {l m n : Type*} [Fintype m] (M : Matrix l m Tᵐᵒᵖ)
    (N : Matrix m n Tᵐᵒᵖ) : ((M * N).map unop)ᵀ = (N.map unop)ᵀ * (M.map unop)ᵀ := by
  ext i j
  simp only [transpose_apply, map_apply, Matrix.mul_apply]
  rw [show unop (∑ k, M j k * N k i) = ∑ k, unop (M j k * N k i) from
    map_sum (MulOpposite.opAddEquiv.symm : Tᵐᵒᵖ ≃+ T) _ _]
  simp

theorem transpose_map_op_mul {l m n : Type*} [Fintype m] (M : Matrix l m T)
    (N : Matrix m n T) : ((M * N).map op)ᵀ = (N.map op)ᵀ * (M.map op)ᵀ := by
  ext i j
  simp only [transpose_apply, map_apply, Matrix.mul_apply]
  rw [show op (∑ k, M j k * N k i) = ∑ k, op (M j k * N k i) from
    map_sum (MulOpposite.opAddEquiv : T ≃+ Tᵐᵒᵖ) _ _]
  simp

omit [Ring T] in
@[simp] theorem transpose_map_op_transpose_map_unop {m n : Type*} (M : Matrix m n Tᵐᵒᵖ) :
    ((M.map unop)ᵀ.map op)ᵀ = M := by
  ext i j
  simp

omit [Ring T] in
@[simp] theorem transpose_map_unop_transpose_map_op {m n : Type*} (M : Matrix m n T) :
    ((M.map op)ᵀ.map unop)ᵀ = M := by
  ext i j
  simp

variable {n : ℕ}

theorem isUnit_of_isUnit_transpose_map_unop {M : Matrix (Fin n) (Fin n) Tᵐᵒᵖ}
    (h : IsUnit (M.map unop)ᵀ) : IsUnit M := by
  have := isUnit_transpose_op h
  rwa [show (of fun i j => op ((M.map unop)ᵀ j i)) = M by ext; simp] at this

theorem isFull_transpose_map_op {A : Matrix (Fin n) (Fin n) T} (h : IsFull A) :
    IsFull (A.map op)ᵀ := by
  intro r hr P Q hPQ
  apply h r hr (Q.map unop)ᵀ (P.map unop)ᵀ
  rw [← transpose_map_unop_mul, hPQ, transpose_map_unop_transpose_map_op]

theorem isFull_transpose_map_unop {A : Matrix (Fin n) (Fin n) Tᵐᵒᵖ} (h : IsFull A) :
    IsFull (A.map unop)ᵀ := by
  intro r hr P Q hPQ
  apply h r hr (Q.map op)ᵀ (P.map op)ᵀ
  rw [← transpose_map_op_mul, hPQ, transpose_map_op_transpose_map_unop]

end Transpose

namespace IsUniversalFieldOfFractions

universe u v

variable {R : Type u} [Ring R] {K : Type v} [DivisionRing K] {ι : R →+* K}

/-- **`Kᵐᵒᵖ` is a universal field of fractions of `Rᵐᵒᵖ`**, via `ι.op`. -/
theorem op (h : IsUniversalFieldOfFractions K ι) :
    IsUniversalFieldOfFractions Kᵐᵒᵖ (RingHom.op ι) where
  fullInverting n A hA := by
    apply isUnit_of_isUnit_transpose_map_unop
    have : ((A.map (RingHom.op ι)).map unop)ᵀ = ((A.map unop)ᵀ).map ι := by
      ext i j; simp
    rw [this]
    exact h.fullInverting n _ (isFull_transpose_map_unop hA)
  exists_lift S _ f hf := by
    let f' : R →+* Sᵐᵒᵖ := (RingHom.op f).comp (RingEquiv.opOp R).toRingHom
    have hf' : IsFullInverting f' := by
      intro n A hA
      apply isUnit_of_isUnit_transpose_map_unop
      have : ((A.map f').map unop)ᵀ = ((A.map MulOpposite.op)ᵀ).map f := by
        ext i j; simp [f']
      rw [this]
      exact hf n _ (isFull_transpose_map_op hA)
    obtain ⟨g, hg⟩ := h.exists_lift Sᵐᵒᵖ f' hf'
    refine ⟨(RingEquiv.opOp S).symm.toRingHom.comp (RingHom.op g), ?_⟩
    ext r
    have := DFunLike.congr_fun hg (unop r)
    simp only [RingHom.coe_comp, Function.comp_apply, f'] at this
    simp [this]
  ext S _ g₁ g₂ hg := by
    let h₁ : K →+* Sᵐᵒᵖ := (RingHom.op g₁).comp (RingEquiv.opOp K).toRingHom
    let h₂ : K →+* Sᵐᵒᵖ := (RingHom.op g₂).comp (RingEquiv.opOp K).toRingHom
    have hh : h₁.comp ι = h₂.comp ι := by
      ext r
      have := DFunLike.congr_fun hg (MulOpposite.op r)
      simp only [RingHom.coe_comp, Function.comp_apply] at this
      simp only [h₁, h₂, RingHom.coe_comp, Function.comp_apply]
      exact congrArg MulOpposite.op this
    have := h.ext Sᵐᵒᵖ h₁ h₂ hh
    ext x
    have hx := DFunLike.congr_fun this (unop x)
    simpa [h₁, h₂] using congrArg unop hx

/-- **Precomposing with a ring isomorphism** keeps a universal field of fractions universal. -/
theorem comp_ringEquiv {R' : Type*} [Ring R'] (h : IsUniversalFieldOfFractions K ι)
    (e : R' ≃+* R) : IsUniversalFieldOfFractions K (ι.comp e.toRingHom) where
  fullInverting n A hA := by
    have hA' : IsFull (A.map e) :=
      isHonest_of_leftInverse e.toRingHom e.symm.toRingHom (fun r => e.symm_apply_apply r) n A hA
    simpa [Matrix.map_map] using h.fullInverting n _ hA'
  exists_lift S _ f hf := by
    have hf' : IsFullInverting (f.comp e.symm.toRingHom) := by
      intro n A hA
      have hA' : IsFull (A.map e.symm) :=
        isHonest_of_leftInverse e.symm.toRingHom e.toRingHom (fun r => e.apply_symm_apply r) n A hA
      simpa [Matrix.map_map] using hf n _ hA'
    obtain ⟨g, hg⟩ := h.exists_lift S _ hf'
    refine ⟨g, ?_⟩
    ext r
    have := DFunLike.congr_fun hg (e r)
    simpa using this
  ext S _ g₁ g₂ hg := by
    refine h.ext S g₁ g₂ ?_
    ext r
    have := DFunLike.congr_fun hg (e.symm r)
    simpa using this

end IsUniversalFieldOfFractions

end DartLean.FreeField
