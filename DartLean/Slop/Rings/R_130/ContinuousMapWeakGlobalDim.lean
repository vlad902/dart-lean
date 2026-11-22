module

public import DartLean.Slop.Dimension.WeakGlobalDimDirectedUnion
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# `w.gl.dim C(X, ℝ) ≤ 2` for every topological space `X`

For `g : Fin m → C(X, ℝ)`, the syzygy module `K = ker (C(X,ℝ)ᵐ → C(X,ℝ), a ↦ ∑ aⱼ gⱼ)` is flat
(`isFlat_ker`), so every finitely generated ideal has flat dimension `≤ 1` and
`w.gl.dim C(X, ℝ) ≤ 2` (`weakGlobalDim_le_two`).

The proof of flatness is the equational criterion.  `K` is cut out *pointwise*
(`a ∈ K ⟺ ∀ t, ∑ aⱼ(t) gⱼ(t) = 0`).  Given a relation `∑ᵢ fᵢ xᵢ = 0` with `xᵢ ∈ K`, let `M(t)` be the
`m × l` matrix with columns `xᵢ(t)`, so `M(t) f(t) = 0` and `g(t)ᵀ M(t) = 0`.  Take the
self-adjoint dilation `H = [[0, M], [Mᵀ, 0]]` and the continuous functions `p(σ) = √|σ|`,
`q(σ) = sign σ · √|σ|` (so `p q = id`, `p⁴ = q⁴ = σ²`).  Then `P = p(H)`, `Q = q(H)` depend
continuously on `t` (continuity of the continuous functional calculus), `P Q = H` gives
`M = P₁,• Q•,₂`, and `p(0) = q(0) = 0` together with `Hv = 0` give `Pv = Qv = 0`, which is exactly
what makes the columns of `P₁,•` lie in `K` and `Q•,₂ f = 0`.  This is a continuous version of
the polar decomposition `M = U|M| = (U|M|^{1/2})·|M|^{1/2}`.

Combined with C. W. Neville, *Flat C(X)-modules and F spaces*, Math. Proc. Cambridge Philos. Soc.
106 (1989) 237–244, Theorem 1-1 (`w.gl.dim C(X) ≤ 1` iff `X` is an F space), this gives
`w.gl.dim C(X) = 2` for every non-F space, e.g. `C([0,1])`.
-/

universe u

namespace DartLean

namespace R_130

open Matrix
open scoped Matrix.Norms.L2Operator

/-- `p(σ) = √σ⁺ + √σ⁻ = √|σ|`. -/
noncomputable def pf (σ : ℝ) : ℝ := √(max σ 0) + √(max (-σ) 0)

/-- `q(σ) = √σ⁺ - √σ⁻ = sign σ · √|σ|`. -/
noncomputable def qf (σ : ℝ) : ℝ := √(max σ 0) - √(max (-σ) 0)

theorem continuous_pf : Continuous pf := by unfold pf; fun_prop

theorem continuous_qf : Continuous qf := by unfold qf; fun_prop

theorem pf_mul_qf (σ : ℝ) : pf σ * qf σ = σ := by
  unfold pf qf
  rcases le_total σ 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), Real.sqrt_zero]
    have := Real.mul_self_sqrt (show 0 ≤ -σ by linarith)
    linarith
  · rw [max_eq_left h, max_eq_right (by linarith), Real.sqrt_zero]
    have := Real.mul_self_sqrt h
    linarith

theorem pf_pow_four (σ : ℝ) : pf σ * pf σ * (pf σ * pf σ) = σ * σ := by
  unfold pf
  rcases le_total σ 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), Real.sqrt_zero, zero_add,
      Real.mul_self_sqrt (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith), Real.sqrt_zero, add_zero,
      Real.mul_self_sqrt h]

theorem qf_pow_four (σ : ℝ) : qf σ * qf σ * (qf σ * qf σ) = σ * σ := by
  unfold qf
  rcases le_total σ 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), Real.sqrt_zero, zero_sub,
      neg_mul_neg, Real.mul_self_sqrt (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith), Real.sqrt_zero, sub_zero,
      Real.mul_self_sqrt h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A symmetric real matrix with `S² v = 0` has `S v = 0`. -/
theorem mulVec_eq_zero_of_mul_self {S : Matrix ι ι ℝ} (hS : Sᵀ = S) {v : ι → ℝ}
    (h : (S * S) *ᵥ v = 0) : S *ᵥ v = 0 := by
  have h0 : (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = 0 := by
    calc (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ v)) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      _ = 0 := by rw [hS, mulVec_mulVec, h, dotProduct_zero]
  exact dotProduct_self_eq_zero.mp h0

omit [Fintype ι] [DecidableEq ι] in
theorem transpose_eq_of_isSelfAdjoint {S : Matrix ι ι ℝ} (hS : IsSelfAdjoint S) : Sᵀ = S := by
  have := hS.star_eq
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

/-- If `H v = 0` and `φ⁴ = σ²`, then `φ(H) v = 0`. -/
theorem cfc_mulVec_eq_zero {H : Matrix ι ι ℝ} (hH : IsSelfAdjoint H) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (h4 : ∀ σ, φ σ * φ σ * (φ σ * φ σ) = σ * σ) {v : ι → ℝ}
    (hv : H *ᵥ v = 0) : cfc φ H *ᵥ v = 0 := by
  set S := cfc φ H with hSdef
  have hS : IsSelfAdjoint S := cfc_predicate φ H
  have hSS : IsSelfAdjoint (S * S) := by
    rw [IsSelfAdjoint, star_mul, hS.star_eq]
  have h4' : S * S * (S * S) = H * H := by
    rw [hSdef, ← cfc_mul φ φ H, ← cfc_mul (fun σ ↦ φ σ * φ σ) (fun σ ↦ φ σ * φ σ) H,
      cfc_congr (fun σ _ ↦ h4 σ), cfc_mul (fun σ ↦ σ) (fun σ ↦ σ) H, cfc_id' ℝ H]
  refine mulVec_eq_zero_of_mul_self (transpose_eq_of_isSelfAdjoint hS) ?_
  refine mulVec_eq_zero_of_mul_self (transpose_eq_of_isSelfAdjoint hSS) ?_
  rw [h4', ← mulVec_mulVec, hv, mulVec_zero]

/-- `P Q = H`. -/
theorem cfc_pf_mul_cfc_qf (H : Matrix ι ι ℝ) (hH : IsSelfAdjoint H) :
    cfc pf H * cfc qf H = H := by
  rw [← cfc_mul pf qf H (continuous_pf.continuousOn) (continuous_qf.continuousOn),
    cfc_congr (fun σ _ ↦ pf_mul_qf σ), cfc_id' ℝ H]

/-- Entries of `cfc φ (H t)` are continuous in `t`. -/
theorem continuous_cfc_entry {X : Type*} [TopologicalSpace X] {φ : ℝ → ℝ} (hφ : Continuous φ)
    {H : X → Matrix ι ι ℝ} (hH : ∀ i j, Continuous fun t ↦ H t i j)
    (hs : ∀ t, IsSelfAdjoint (H t)) (i j : ι) : Continuous fun t ↦ cfc φ (H t) i j := by
  have h1 : Continuous H := continuous_pi fun i ↦ continuous_pi fun j ↦ hH i j
  have := Continuous.cfc_of_mem_nhdsSet φ (s := Set.univ) (by simp) h1 hs hφ.continuousOn
  exact (continuous_apply j).comp ((continuous_apply i).comp this)

section Flat

open DirectedUnionWGD

variable {X : Type u} [TopologicalSpace X]

/-- The self-adjoint dilation `[[0, M], [Mᵀ, 0]]`. -/
noncomputable abbrev dil {m l : ℕ} (M : Matrix (Fin m) (Fin l) ℝ) :
    Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℝ :=
  fromBlocks 0 M Mᵀ 0

theorem isSelfAdjoint_dil {m l : ℕ} (M : Matrix (Fin m) (Fin l) ℝ) : IsSelfAdjoint (dil M) := by
  rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  simp [dil, fromBlocks_transpose]

/-- **The syzygy module of finitely many elements of `C(X, ℝ)` is flat.** -/
theorem isFlat_ker {m : ℕ} (g : Fin m → C(X, ℝ)) :
    Module.Flat C(X, ℝ) (LinearMap.ker (L g)) := by
  classical
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx ↦ ?_
  -- the matrix `M(t)` with columns `xᵢ(t)`
  let M : X → Matrix (Fin m) (Fin l) ℝ := fun t j i ↦ ((x i : Fin m → C(X, ℝ)) j) t
  let H : X → Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℝ := fun t ↦ dil (M t)
  have hHs : ∀ t, IsSelfAdjoint (H t) := fun t ↦ isSelfAdjoint_dil (M t)
  have hHc : ∀ i j, Continuous fun t ↦ H t i j := by
    rintro (i | i) (j | j) <;>
      simp only [H, dil, M] <;> fun_prop
  let P : X → Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℝ := fun t ↦ cfc pf (H t)
  let Q : X → Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℝ := fun t ↦ cfc qf (H t)
  have hPc := continuous_cfc_entry continuous_pf hHc hHs
  have hQc := continuous_cfc_entry continuous_qf hHc hHs
  let e : Fin (m + l) ≃ Fin m ⊕ Fin l := finSumFinEquiv.symm
  -- `H(t) (g(t), 0) = 0`
  have hHg : ∀ t, H t *ᵥ Sum.elim (fun j ↦ g j t) 0 = 0 := by
    intro t
    ext (j | i)
    · simp [H, dil, fromBlocks_mulVec]
    · have hx := (x i).property
      rw [LinearMap.mem_ker] at hx
      have := congrArg (fun F : C(X, ℝ) ↦ F t) hx
      simp only [L, Fintype.linearCombination_apply, ContinuousMap.coe_sum,
        Finset.sum_apply, smul_eq_mul, ContinuousMap.zero_apply] at this
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, H, dil, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, M]
      simp only [ContinuousMap.mul_apply] at this
      exact Eq.trans (Finset.sum_congr rfl fun j _ ↦ rfl) this
  -- `H(t) (0, f(t)) = 0`
  have hHf : ∀ t, H t *ᵥ Sum.elim 0 (fun i ↦ f i t) = 0 := by
    intro t
    ext (j | i)
    · have := congrArg (fun F : Fin m → C(X, ℝ) ↦ F j t) (congrArg Subtype.val hfx)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ContinuousMap.coe_sum, ContinuousMap.mul_apply,
        ZeroMemClass.coe_zero, Pi.zero_apply, ContinuousMap.zero_apply] at this
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, H, dil, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, M]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · simp [H, dil, fromBlocks_mulVec]
  have hPg : ∀ t, P t *ᵥ Sum.elim (fun j ↦ g j t) 0 = 0 := fun t ↦
    cfc_mulVec_eq_zero (hHs t) continuous_pf pf_pow_four (hHg t)
  have hQf : ∀ t, Q t *ᵥ Sum.elim 0 (fun i ↦ f i t) = 0 := fun t ↦
    cfc_mulVec_eq_zero (hHs t) continuous_qf qf_pow_four (hHf t)
  have hPsymm : ∀ t, (P t)ᵀ = P t := fun t ↦
    transpose_eq_of_isSelfAdjoint (cfc_predicate pf (H t))
  have hPQ : ∀ t, P t * Q t = H t := fun t ↦ cfc_pf_mul_cfc_qf (H t) (hHs t)
  -- the factorization
  let a : Fin l → Fin (m + l) → C(X, ℝ) := fun i k ↦ ⟨fun t ↦ Q t (e k) (Sum.inr i), hQc _ _⟩
  let y₀ : Fin (m + l) → Fin m → C(X, ℝ) := fun k j ↦ ⟨fun t ↦ P t (Sum.inl j) (e k), hPc _ _⟩
  have hy : ∀ k, y₀ k ∈ LinearMap.ker (L g) := by
    intro k
    rw [LinearMap.mem_ker]
    ext t
    have := congrFun (hPg t) (e k)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
    simp only [L, Fintype.linearCombination_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      smul_eq_mul, ContinuousMap.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change P t (Sum.inl j) (e k) * g j t = _
    rw [← hPsymm t, transpose_apply, hPsymm t]
  refine ⟨m + l, a, fun k ↦ ⟨y₀ k, hy k⟩, fun i ↦ ?_, fun k ↦ ?_⟩
  · apply Subtype.ext
    ext j t
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ContinuousMap.coe_sum, ContinuousMap.mul_apply]
    have h1 := congrFun (congrFun (hPQ t) (Sum.inl j)) (Sum.inr i)
    simp only [H, dil, fromBlocks_apply₁₂, Matrix.mul_apply] at h1
    change M t j i = _
    rw [← h1, ← e.sum_comp]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · ext t
    have := congrFun (hQf t) (e k)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at this
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply,
      ContinuousMap.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **`w.gl.dim C(X, ℝ) ≤ 2`** for every topological space `X`. -/
theorem weakGlobalDim_le_two (X : Type u) [TopologicalSpace X] :
    weakGlobalDim C(X, ℝ) ≤ 2 := by
  refine weakGlobalDim_le_of_fg_flat_comm 2 fun I hI ↦ ?_
  obtain ⟨m, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hrange : Submodule.span C(X, ℝ) (Set.range g) = LinearMap.range (L g) := by
    rw [Fintype.range_linearCombination]
  rw [hrange]
  have hK : IsFlat C(X, ℝ) (LinearMap.ker (L g)) := (isFlat_iff_flat _).mpr (isFlat_ker g)
  have hI2 : HasFlatDimensionLT 2 (ModuleCat.of C(X, ℝ) (LinearMap.range (L g))) := by
    refine (hasFlatDimensionLT_succ_iff_ker 1 _).mpr ⟨ModuleCat.of C(X, ℝ) (Fin m → C(X, ℝ)),
      ModuleCat.ofHom (L g).rangeRestrict, (isFlat_iff_flat _).mpr inferInstance,
      LinearMap.surjective_rangeRestrict _, ?_⟩
    refine (hasFlatDimensionLT_one_iff' _).mpr ?_
    change IsFlat C(X, ℝ) (LinearMap.ker (L g).rangeRestrict)
    rw [LinearMap.ker_rangeRestrict]
    exact @hK
  refine (hasFlatDimensionLT_succ_iff_ker 2 _).mpr ⟨ModuleCat.of C(X, ℝ) C(X, ℝ),
    ModuleCat.ofHom (LinearMap.range (L g)).mkQ, (isFlat_iff_flat _).mpr inferInstance,
    Submodule.mkQ_surjective _, ?_⟩
  change HasFlatDimensionLT 2
    (ModuleCat.of C(X, ℝ) (LinearMap.ker (LinearMap.range (L g)).mkQ))
  rw [Submodule.ker_mkQ]
  exact hI2

end Flat

end R_130

end DartLean
