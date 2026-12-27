module

public import DartLean.Slop.Rings.R_142.RightIdeals

@[expose] public section

namespace DartLean

open scoped TensorProduct
open TensorProduct Module

/-! # Density in `RING_000142`: every nonzero element generates `ε₀ = e₀ ⊗ e₀`

For every `x ≠ 0` in `R_142 = R_93 ⊗_ℚ R_93` there are `a, b` with `a x b = ε₀ := e₀ ⊗ e₀`
(`R_142.exists_mul_mul_eq_Pelt_zero`).  This is the root lemma `(★)`; it gives primeness at once.

* The matrix coefficients `r ↦ (r e_k)_i` separate the points of `R_93`, hence (over a field)
  their tensor products separate the points of `R_93 ⊗ R_93` (`exists_map_tensor_ne_zero`).
* Multiplying by `eᵢ ⊗ eⱼ` on the left does not change the `(i,k),(j,l)` coefficients, so
  `(eᵢ ⊗ eⱼ) x ≠ 0` for some `i, j`; it lies in the *simple* right ideal `(eᵢ ⊗ eⱼ)R`, so it
  generates `eᵢ ⊗ eⱼ`; and matrix units move `eᵢ ⊗ eⱼ` to `e₀ ⊗ e₀`. -/

section Separation

variable {K A B ι κ : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

/-- **Separating families of functionals tensor to a separating family.**  Over a field, if the
`f i` separate the points of `A` and the `g j` those of `B`, then the `f i ⊗ g j` separate the
points of `A ⊗ B`. -/
theorem exists_map_tensor_ne_zero (f : ι → A →ₗ[K] K) (hf : ∀ a, (∀ i, f i a = 0) → a = 0)
    (g : κ → B →ₗ[K] K) (hg : ∀ b, (∀ j, g j b = 0) → b = 0) {t : A ⊗[K] B} (ht : t ≠ 0) :
    ∃ i j, TensorProduct.lid K K (TensorProduct.map (f i) (g j) t) ≠ 0 := by
  classical
  set bB := Module.Basis.ofVectorSpace K B
  set e := TensorProduct.equivFinsuppOfBasisRight (M := A) bB
  have het : e t ≠ 0 := fun h => ht (by simpa using congrArg e.symm h)
  obtain ⟨β, hβ⟩ : ∃ β, e t β ≠ 0 := by
    by_contra hno
    push Not at hno
    exact het (Finsupp.ext hno)
  obtain ⟨i, hi⟩ : ∃ i, f i (e t β) ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hβ (hf _ hno)
  set u : B := TensorProduct.lid K B (TensorProduct.map (f i) LinearMap.id t)
  have hrepr : ∀ s : A ⊗[K] B, ∀ γ,
      bB.repr (TensorProduct.lid K B (TensorProduct.map (f i) LinearMap.id s)) γ
        = f i (e s γ) := by
    intro s γ
    induction s using TensorProduct.inductionOn with
    | tmul a b =>
        simp [e, mul_comm]
    | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  have hu : u ≠ 0 := by
    intro h
    have := hrepr t β
    rw [show TensorProduct.lid K B (TensorProduct.map (f i) LinearMap.id t) = u from rfl, h,
      map_zero, zero_apply] at this
    exact hi this.symm
  obtain ⟨j, hj⟩ : ∃ j, g j u ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hu (hg _ hno)
  refine ⟨i, j, ?_⟩
  have key : ∀ s : A ⊗[K] B, TensorProduct.lid K K (TensorProduct.map (f i) (g j) s)
      = g j (TensorProduct.lid K B (TensorProduct.map (f i) LinearMap.id s)) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [key]
  exact hj

end Separation

namespace R_93

/-- The matrix coefficient `r ↦ (r e_k)_i` on `R_93`. -/
noncomputable def coef (i k : ℕ) : R_93 →ₗ[ℚ] ℚ :=
  (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) i) ∘ₗ (LinearMap.applyₗ (Finsupp.single k (1 : ℚ))) ∘ₗ
    (R_93Sub.val : R_93Sub →ₐ[ℚ] Module.End ℚ (ℕ →₀ ℚ)).toLinearMap

theorem coef_apply (i k : ℕ) (r : R_93) :
    coef i k r = (R_93.toEnd r (Finsupp.single k (1 : ℚ))) i := rfl

/-- An element of `R_93` with all matrix coefficients zero is zero. -/
theorem eq_zero_of_coef (r : R_93) (h : ∀ p : ℕ × ℕ, coef p.1 p.2 r = 0) : r = 0 := by
  refine R_93.toEnd_injective ?_
  rw [map_zero]
  refine Finsupp.lhom_ext fun k c => ?_
  rw [LinearMap.zero_apply]
  have hk : R_93.toEnd r (Finsupp.single k 1) = 0 :=
    Finsupp.ext fun i => by simpa [coef_apply] using h (i, k)
  rw [show Finsupp.single k c = c • Finsupp.single k (1 : ℚ) by simp, map_smul, hk, smul_zero]

theorem coef_coordElt_mul (i k : ℕ) (r : R_93) : coef i k (coordElt i * r) = coef i k r := by
  rw [coef_apply, coef_apply, map_mul, mul_apply_eq_comp, toEnd_coordElt_apply]
  simp

/-- The matrix unit `E_{ij} = δ_j^* ⊗ e_i`. -/
noncomputable def mUnit (i j : ℕ) : R_93 := rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) j) (Finsupp.single i 1)

theorem mUnit_mul_coordElt_mul_mUnit (i : ℕ) :
    mUnit 0 i * coordElt i * mUnit i 0 = coordElt 0 := by
  rw [mUnit, mUnit, coordElt_eq, rankOneElt_mul_rankOneElt, rankOneElt_mul_rankOneElt]
  congr 1
  change (((FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) i) (Finsupp.single i 1) •
      FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) i) (Finsupp.single i 1)) •
      FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 0 = FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 0
  simp [FunLike.evalLinearMap_apply]

theorem mUnit_mul_mUnit (i j k l : ℕ) :
    mUnit i j * mUnit k l = (Finsupp.single k (1 : ℚ) j) • mUnit i l := by
  rw [mUnit, mUnit, mUnit, rankOneElt_mul_rankOneElt, ← rankOneB_apply, ← rankOneB_apply,
    map_smul, LinearMap.smul_apply]
  rfl

theorem coordElt_eq_mUnit (i : ℕ) : coordElt i = mUnit i i := rfl

theorem coef_mUnit_mul (i k l : ℕ) (a : R_93) : coef l k (mUnit l i * a) = coef i k a := by
  rw [coef_apply, coef_apply, map_mul, mul_apply_eq_comp, mUnit, toEnd_rankOneElt]
  simp [FunLike.evalLinearMap_apply]

theorem coef_mul_mUnit (i k l : ℕ) (a : R_93) : coef l k (a * mUnit i k) = coef l i a := by
  rw [coef_apply, coef_apply, map_mul, mul_apply_eq_comp, mUnit, toEnd_rankOneElt]
  simp [FunLike.evalLinearMap_apply]

theorem coordElt_mul_mul_coordElt (i : ℕ) (a : R_93) :
    coordElt i * a * coordElt i = coef i i a • coordElt i := by
  refine R_93.toEnd_injective (LinearMap.ext fun v => ?_)
  simp only [map_mul, mul_apply_eq_comp, toEnd_coordElt_apply, toEnd_smul,
    LinearMap.smul_apply, map_smul, coef_apply, smul_smul]
  rw [mul_comm]

/-- `coef i k a = (a e_k)_i` vanishes for all large `i`. -/
theorem exists_coef_eq_zero (k : ℕ) (a : R_93) : ∃ N, ∀ i ≥ N, coef i k a = 0 := by
  refine ⟨(R_93.toEnd a (Finsupp.single k 1)).support.sup id + 1, fun i hi => ?_⟩
  rw [coef_apply]
  refine Finsupp.notMem_support_iff.mp fun hmem => ?_
  have := Finset.le_sup (f := id) hmem
  simp only [id] at this
  omega

end R_93

namespace R_142

/-- The tensor coefficient `x ↦ c_{ik}(x) c_{jl}(x)` on `R_142`. -/
noncomputable def coef2 (i j k l : ℕ) : R_142 →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ TensorProduct.map (R_93.coef i k) (R_93.coef j l)

theorem coef2_tmul (i j k l : ℕ) (a b : R_93) :
    coef2 i j k l (a ⊗ₜ[ℚ] b) = R_93.coef i k a * R_93.coef j l b := by
  rw [coef2, LinearMap.comp_apply, TensorProduct.map_tmul]
  rfl

theorem coef2_Pelt_mul (i j k l : ℕ) (x : R_142) : coef2 i j k l (Pelt i j * x) = coef2 i j k l x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      rw [Pelt, Algebra.TensorProduct.tmul_mul_tmul]
      rw [coef2_tmul, coef2_tmul, R_93.coef_coordElt_mul, R_93.coef_coordElt_mul]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]

theorem exists_Pelt_mul_ne_zero {x : R_142} (hx : x ≠ 0) : ∃ i j, Pelt i j * x ≠ 0 := by
  obtain ⟨⟨i, k⟩, ⟨j, l⟩, h⟩ := exists_map_tensor_ne_zero (K := ℚ)
    (fun p : ℕ × ℕ => R_93.coef p.1 p.2) (fun r hr => R_93.eq_zero_of_coef r hr)
    (fun p : ℕ × ℕ => R_93.coef p.1 p.2) (fun r hr => R_93.eq_zero_of_coef r hr)
    (t := (x : TensorProduct ℚ R_93 R_93)) hx
  refine ⟨i, j, fun h0 => h ?_⟩
  have := coef2_Pelt_mul i j k l x
  rw [h0, map_zero] at this
  exact this.symm

/-- A nonzero element of the simple right ideal `(eᵢ ⊗ eⱼ)R` generates `eᵢ ⊗ eⱼ`. -/
theorem exists_mul_eq_Pelt {i j : ℕ} {x : R_142} (hx : x ∈ rIdeal (Pelt i j)) (hx0 : x ≠ 0) :
    ∃ b, x * b = Pelt i j := by
  obtain ⟨ξ, hξ⟩ := exists_theta_eq hx
  have hξ0 : ξ ≠ 0 := by
    intro h
    rw [h, map_zero] at hξ
    exact hx0 hξ.symm
  obtain ⟨w, w', hne⟩ :=
    exists_dualDistrib_ne_zero (K := ℚ) (V := ℕ →₀ ℚ) (W := ℕ →₀ ℚ) hξ0
  set c := TensorProduct.dualDistrib ℚ (ℕ →₀ ℚ) (ℕ →₀ ℚ) ξ (w ⊗ₜ[ℚ] w')
  have hmul : x * rankOnePair i j w w' = c • Pelt i j := by
    rw [← hξ]
    exact Theta_mul_rankOne i j w w' ξ
  refine ⟨c⁻¹ • rankOnePair i j w w', ?_⟩
  rw [mul_smul_comm, hmul, smul_smul, inv_mul_cancel₀ hne, one_smul]

theorem coef2_add (i j k l : ℕ) (x y : R_142) :
    coef2 i j k l (x + y) = coef2 i j k l x + coef2 i j k l y := map_add _ x y

/-- **Corner `(C)`**: `ε₀ R ε₀ = ℚ ε₀`. -/
theorem Pelt_mul_mul_Pelt (z : R_142) : Pelt 0 0 * z * Pelt 0 0 = coef2 0 0 0 0 z • Pelt 0 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
      rw [Pelt, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        R_93.coordElt_mul_mul_coordElt, R_93.coordElt_mul_mul_coordElt, coef2_tmul,
        TensorProduct.smul_tmul_smul, mul_comm]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy, coef2_add, add_smul]

theorem Pelt_mul_Pelt (i j : ℕ) : Pelt i j * Pelt i j = Pelt i j := by
  rw [Pelt, Algebra.TensorProduct.tmul_mul_tmul, R_93.coordElt_mul_coordElt_self,
    R_93.coordElt_mul_coordElt_self]

/-- **Density `(★)`**: every nonzero `x` has `a x b = ε₀ = e₀ ⊗ e₀`. -/
theorem exists_mul_mul_eq_Pelt_zero {x : R_142} (hx : x ≠ 0) :
    ∃ a b : R_142, a * x * b = Pelt 0 0 := by
  obtain ⟨i, j, hij⟩ := exists_Pelt_mul_ne_zero hx
  obtain ⟨b, hb⟩ := exists_mul_eq_Pelt (mem_rIdeal.mpr ⟨x, rfl⟩) hij
  refine ⟨tp (R_93.mUnit 0 i) (R_93.mUnit 0 j) * Pelt i j,
    b * tp (R_93.mUnit i 0) (R_93.mUnit j 0), ?_⟩
  calc tp (R_93.mUnit 0 i) (R_93.mUnit 0 j) * Pelt i j * x * (b * tp (R_93.mUnit i 0) (R_93.mUnit j 0))
      = tp (R_93.mUnit 0 i) (R_93.mUnit 0 j) * (Pelt i j * x * b) *
          tp (R_93.mUnit i 0) (R_93.mUnit j 0) := by noncomm_ring
    _ = Pelt 0 0 := by
        rw [hb, Pelt_eq_tp, tp_mul_tp, tp_mul_tp, R_93.mUnit_mul_coordElt_mul_mUnit,
          R_93.mUnit_mul_coordElt_mul_mUnit, Pelt_eq_tp]

/-- **`R ε₀` is a minimal left ideal**: if `y ε₀ ≠ 0` then `ε₀ ∈ R y ε₀`. -/
theorem exists_mul_mul_Pelt_zero_eq {y : R_142} (hy : y * Pelt 0 0 ≠ 0) :
    ∃ d : R_142, d * y * Pelt 0 0 = Pelt 0 0 := by
  obtain ⟨a, b, hab⟩ := exists_mul_mul_eq_Pelt_zero hy
  refine ⟨coef2 0 0 0 0 b • (Pelt 0 0 * a), ?_⟩
  calc coef2 0 0 0 0 b • (Pelt 0 0 * a) * y * Pelt 0 0
      = (Pelt 0 0 * a * y * Pelt 0 0) * (coef2 0 0 0 0 b • Pelt 0 0) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
        congr 1
        rw [mul_assoc (Pelt 0 0 * a * y) (Pelt 0 0) (Pelt 0 0), Pelt_mul_Pelt]
    _ = Pelt 0 0 * (a * (y * Pelt 0 0) * b) * Pelt 0 0 := by
        rw [← Pelt_mul_mul_Pelt]
        have := Pelt_mul_Pelt 0 0
        simp only [mul_assoc] at this ⊢
        rw [← mul_assoc (Pelt 0 0) (Pelt 0 0) (b * Pelt 0 0), this]
    _ = Pelt 0 0 := by rw [hab, Pelt_mul_Pelt, Pelt_mul_Pelt]

/-- The left-hand analogue of `exists_Pelt_mul_ne_zero`. -/
theorem exists_mul_Pelt_ne_zero {x : R_142} (hx : x ≠ 0) : ∃ i j, x * Pelt i j ≠ 0 := by
  obtain ⟨⟨i, k⟩, ⟨j, l⟩, h⟩ := exists_map_tensor_ne_zero (K := ℚ)
    (fun p : ℕ × ℕ => R_93.coef p.1 p.2) (fun r hr => R_93.eq_zero_of_coef r hr)
    (fun p : ℕ × ℕ => R_93.coef p.1 p.2) (fun r hr => R_93.eq_zero_of_coef r hr)
    (t := (x : TensorProduct ℚ R_93 R_93)) hx
  refine ⟨k, l, fun h0 => h ?_⟩
  have : ∀ z : R_142, coef2 i j k l (z * Pelt k l) = coef2 i j k l z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
        rw [Pelt, Algebra.TensorProduct.tmul_mul_tmul, coef2_tmul, coef2_tmul,
          R_93.coordElt_eq_mUnit, R_93.coordElt_eq_mUnit, R_93.coef_mul_mUnit,
          R_93.coef_mul_mUnit]
    | add x y hx hy => rw [add_mul, coef2_add, coef2_add, hx, hy]
  have h1 := this x
  rw [h0, map_zero] at h1
  exact h1.symm

end R_142

end DartLean
