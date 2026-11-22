module

public import DartLean.Slop.Rings.R_86.P_87
public import DartLean.Slop.Dimension.CountableWeakGlobalDimTwo
public import DartLean.Slop.Dimension.WeakGlobalDimSymmetric

@[expose] public section

namespace DartLean

open MvPolynomial Matrix R_86 R_86.Coh

/-! # `DIM_000005` and `DIM_000004` lower bounds for `RING_000086`: `w.gl.dim R ≥ 3`

Work in the generic-matrix model `Θ : R_86 ↪ M₂(ℚ[t,u,v])` of `P_87.lean`, with `c = uv - vu`,
`τ = tr v` and `m_j = τʲ c ∈ R`.  Let `I = R m₀ + R m₁` and `f : R² ↠ I`, `(a₀, a₁) ↦ a₀m₀ + a₁m₁`.

* Every element `y` of `K = ker f` has `Θ(y₁) ∈ c M₂` (Step 3 of `P_87.lean`: `Θ y₀ = -τ Θ y₁`).
* `x₀ = (-m₁, m₀)` and `x₁ = (-m₂, m₁)` lie in `K`, and `(-m₁) x₀ + m₀ x₁ = 0`.
* If `K` were flat, this relation would be trivial: `x_i = ∑ a_{ij} y_j` with `y_j ∈ K` and
  `-m₁ a_{0j} + m₀ a_{1j} = 0`.  Cancelling `c` gives `Θ a_{1j} = τ Θ a_{0j}`, so
  `Θ a_{0j} ∈ c M₂` (Step 3 again).  Reading off the second coordinate of `x₀`,
  `c = ∑ (c s_j)(c s'_j)`, so `1 = ∑ s_j c s'_j`; at `u = v = 0` this says `1 = 0`.

So `K` is not flat.  If `w.gl.dim R ≤ 2`, the left ideal `I` has flat dimension `≤ 1`, hence the
kernel of any flat cover of it — in particular `K` — is flat.  Therefore `w.gl.dim R ≥ 3`, and the
global dimension is `≥ 3` on both sides.  All three values are in fact `∞` (Small–Stafford template with
`L/I ≅ ⊕ R/L`), not yet
formalized. -/

namespace R_86

/-- The map `M₂(ℚ[t,u,v]) → M₂(ℚ)`, evaluating every variable at `0`. -/
noncomputable def ev0 : M2P →+* Matrix (Fin 2) (Fin 2) ℚ :=
  (MvPolynomial.constantCoeff : Poly_86 →+* ℚ).mapMatrix

theorem ev0_cM : ev0 cM = 0 := by
  have hu : ev0 uM = 0 := by ext i j; simp [ev0, uM]
  have hv : ev0 vM = 0 := by ext i j; simp [ev0, vM]
  rw [cM, map_sub, map_mul, map_mul, hu, hv]; simp

/-- `1 ∉ M₂ · c · M₂` (sums of products). -/
theorem not_one_eq_sum {k : ℕ} (s s' : Fin k → M2P) : (1 : M2P) ≠ ∑ j, s j * cM * s' j := by
  intro h
  have := congrArg ev0 h
  rw [map_one, map_sum] at this
  simp only [map_mul, ev0_cM, mul_zero, zero_mul, Finset.sum_const_zero] at this
  exact one_ne_zero this

end R_86

open R_86 in
/-- **`DIM_000005` lower bound for `RING_000086`: `w.gl.dim R ≥ 3`.** -/
theorem three_le_weakGlobalDim_R_86 : 3 ≤ weakGlobalDim R_86 := by
  by_contra hlt
  have h2 : weakGlobalDim R_86 ≤ 2 := by
    have h3 : weakGlobalDim R_86 < ((2 : ℕ) : WithBot ℕ∞) + 1 := by
      exact_mod_cast not_le.mp hlt
    exact_mod_cast ENat.WithBot.lt_add_one_iff.mp h3
  set c0 := mm 0 with hc0
  set c1 := mm 1 with hc1
  set I : Ideal R_86 := Submodule.span R_86 {c0, c1} with hI
  set f0 : (Fin 2 → R_86) →ₗ[R_86] R_86 :=
    (LinearMap.proj 0 : (Fin 2 → R_86) →ₗ[R_86] R_86).smulRight c0 +
      (LinearMap.proj 1 : (Fin 2 → R_86) →ₗ[R_86] R_86).smulRight c1 with hf0
  have hf0_apply : ∀ a, f0 a = a 0 * c0 + a 1 * c1 := fun a => rfl
  have hmem : ∀ a, f0 a ∈ I := fun a =>
    Submodule.mem_span_pair.mpr ⟨a 0, a 1, by rw [hf0_apply]; rfl⟩
  set f : (Fin 2 → R_86) →ₗ[R_86] ↥I := f0.codRestrict I hmem with hf
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    exact ⟨![a, b], Subtype.ext (by simp [hf, hf0_apply, smul_eq_mul])⟩
  have hflat : IsFlat R_86 (LinearMap.ker f) :=
    CountableWeakGlobalDimTwo.isFlat_ker_of_hasFlatDimensionLT_two
      (CountableWeakGlobalDimTwo.hasFlatDimensionLT_two_ideal h2 I)
      (isFlat_of_projective _) f hsurj
  have hker : ∀ a, a ∈ LinearMap.ker f ↔ Theta (a 0) * cM + Theta (a 1) * (tau • cM) = 0 := by
    intro a
    rw [LinearMap.mem_ker, hf, Subtype.ext_iff, LinearMap.codRestrict_apply,
      ZeroMemClass.coe_zero, hf0_apply, ← Theta_injective.eq_iff, map_add, map_mul, map_mul,
      map_zero, hc0, hc1, Theta_mm, Theta_mm, pow_zero, one_smul, pow_one]
  -- second coordinates of syzygies are in `c M₂`
  have hK1 : ∀ y ∈ LinearMap.ker f, InC (Theta (y 1)) := by
    intro y hy
    have h1 := (hker y).mp hy
    rw [Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.add_mul] at h1
    refine InC_of_tau (b' := Theta (-(y 0))) (Theta_mem _) (Theta_mem _) ?_
    rw [map_neg, eq_neg_iff_add_eq_zero, add_comm]
    exact mul_cM_eq_zero h1
  -- the two syzygies
  have hx0 : (![-mm 1, mm 0] : Fin 2 → R_86) ∈ LinearMap.ker f := by
    rw [hker]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, Theta_mm, pow_zero, one_smul,
      pow_one, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, neg_add_cancel]
  have hx1 : (![-mm 2, mm 1] : Fin 2 → R_86) ∈ LinearMap.ker f := by
    rw [hker]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, Theta_mm, pow_one,
      Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two, neg_add_cancel]
  set x : Fin 2 → LinearMap.ker f := ![⟨_, hx0⟩, ⟨_, hx1⟩] with hx
  set g : Fin 2 → R_86 := ![-mm 1, mm 0] with hg
  have hrel : ∑ i, g i • x i = 0 := by
    apply Subtype.ext
    funext k
    apply Theta_injective
    simp only [Fin.sum_univ_two, hg, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, map_zero]
    fin_cases k <;>
      simp [Theta_mm, smul_smul, pow_two]
  obtain ⟨k, a, y, hxa, hga⟩ := hflat hrel
  -- the coefficients `a 0 j` have `Θ` in `c M₂`
  have hA : ∀ j, InC (Theta (a 0 j)) := by
    intro j
    have h := congrArg Theta (hga j)
    simp only [Fin.sum_univ_two, hg, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
      map_mul, map_neg, map_zero, Theta_mm, pow_zero, one_smul, pow_one] at h
    rw [Matrix.neg_mul, Matrix.smul_mul, ← Matrix.mul_smul, neg_add_eq_sub, sub_eq_zero] at h
    exact InC_of_tau (Theta_mem _) (Theta_mem _) (cM_mul_cancel h).symm
  -- second coordinate of `x 0`
  have h0 := congrArg (fun z : LinearMap.ker f => Theta ((z : Fin 2 → R_86) 1)) (hxa 0)
  simp only [hx, Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_sum,
    Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    Theta_mm, pow_zero, one_smul] at h0
  choose s hs using hA
  choose s' hs' using fun j => hK1 (y j) (y j).property
  have h1 : cM * 1 = cM * ∑ j, s j * cM * s' j := by
    rw [Matrix.mul_one]
    conv_lhs => rw [h0]
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs j, hs' j]
    simp only [Matrix.mul_assoc]
  exact not_one_eq_sum s s' (cM_mul_cancel h1)

/-- **`DIM_000004` (left) lower bound for `RING_000086`: `l.gl.dim R ≥ 3`.** -/
theorem three_le_globalDimension_R_86 : 3 ≤ globalDimension.{0} R_86 :=
  three_le_weakGlobalDim_R_86.trans (weakGlobalDim_le_globalDimension R_86)

/-- **`DIM_000004` (right) lower bound for `RING_000086`: `r.gl.dim R ≥ 3`.** -/
theorem three_le_globalDimension_R_86_op : 3 ≤ globalDimension.{0} R_86ᵐᵒᵖ :=
  three_le_weakGlobalDim_R_86.trans (weakGlobalDim_le_globalDimension_op R_86)

end DartLean
