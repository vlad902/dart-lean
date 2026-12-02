module

public import DartLean.Slop.Rings.R_86.Grading
public import DartLean.Slop.Dimension.SmallStaffordFlatDim
public import DartLean.Slop.Dimension.WeakGlobalDimSymmetric
public import DartLean.Slop.Rings.R_86.Coefficients

@[expose] public section

namespace DartLean

open MvPolynomial Matrix R_86 R_86.Coh

/-! # `DIM_000005` and `DIM_000004` for `RING_000086`: all three are `∞`

Work in the generic-matrix model `Θ : R_86 ↪ M₂(ℚ[t,u,v])` of `P_87.lean`, with `c = uv - vu`,
`τ = tr v` and `m_j = τʲ c ∈ R`.  Let `I = R m₀ + R m₁` and `f : R² ↠ I`, `(a₀, a₁) ↦ a₀m₀ + a₁m₁`.

**The syzygy is not flat** (`not_isFlat_ker_fI`).
* Every element `y` of `K = ker f` has `Θ(y₁) ∈ c M₂` (Step 3 of `P_87.lean`: `Θ y₀ = -τ Θ y₁`).
* `x₀ = (-m₁, m₀)` and `x₁ = (-m₂, m₁)` lie in `K`, and `(-m₁) x₀ + m₀ x₁ = 0`.
* If `K` were flat, this relation would be trivial: `x_i = ∑ a_{ij} y_j` with `y_j ∈ K` and
  `-m₁ a_{0j} + m₀ a_{1j} = 0`.  Cancelling `c` gives `Θ a_{1j} = τ Θ a_{0j}`, so
  `Θ a_{0j} ∈ c M₂` (Step 3 again).  Reading off the second coordinate of `x₀`,
  `c = ∑ (c s_j)(c s'_j)`, so `1 = ∑ s_j c s'_j`; at `u = v = 0` this says `1 = 0`.

**Small–Stafford** (Israel J. Math. **51** (1985), Thm 3.4, in the left-module form).  `K ≅ L`
with `L = {g : τ g ∈ R}` (`eK`), and `L / I ≅ ⊕_{k ∈ Jn} R / L` with basis the classes of
`c · nf k` (`Coefficients.lean`, `Grading.lean`).  `SmallStafford.weakGlobalDim_eq_top_of_smallStafford`
then gives `w.gl.dim R = ∞`, hence both global dimensions are `∞`. -/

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

namespace R_86.SS

/-- `I = R c + R τc`. -/
noncomputable def Iid : Submodule R_86 R_86 := Submodule.span R_86 {mm 0, mm 1}

/-- `(a₀, a₁) ↦ a₀ c + a₁ τc`. -/
noncomputable def f0 : (Fin 2 → R_86) →ₗ[R_86] R_86 :=
  (LinearMap.proj 0 : (Fin 2 → R_86) →ₗ[R_86] R_86).smulRight (mm 0) +
    (LinearMap.proj 1 : (Fin 2 → R_86) →ₗ[R_86] R_86).smulRight (mm 1)

theorem f0_apply (a : Fin 2 → R_86) : f0 a = a 0 * mm 0 + a 1 * mm 1 := rfl

theorem f0_mem (a : Fin 2 → R_86) : f0 a ∈ Iid :=
  Submodule.mem_span_pair.mpr ⟨a 0, a 1, by rw [f0_apply]; rfl⟩

/-- The presentation `R² ↠ I`. -/
noncomputable def fI : (Fin 2 → R_86) →ₗ[R_86] Iid := f0.codRestrict Iid f0_mem

theorem fI_surjective : Function.Surjective fI := by
  rintro ⟨x, hx⟩
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
  exact ⟨![a, b], Subtype.ext (by simp [fI, f0_apply, smul_eq_mul])⟩

theorem syz_eq (a b : M2P) : a * cM + b * (tau • cM) = (a + tau • b) * cM := by
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]

theorem mem_ker_fI (a : Fin 2 → R_86) :
    a ∈ LinearMap.ker fI ↔ Theta (a 0) * cM + Theta (a 1) * (tau • cM) = 0 := by
  rw [LinearMap.mem_ker, fI, Subtype.ext_iff, LinearMap.codRestrict_apply,
    ZeroMemClass.coe_zero, f0_apply, ← Theta_injective.eq_iff, map_add, map_mul, map_mul,
    map_zero, Theta_mm, Theta_mm, pow_zero, one_smul, pow_one]

/-- **The syzygy `ker (R² ↠ I)` is not flat.** -/
theorem not_isFlat_ker_fI : ¬ IsFlat R_86 (LinearMap.ker fI) := by
  intro hflat
  -- second coordinates of syzygies are in `c M₂`
  have hK1 : ∀ y ∈ LinearMap.ker fI, InC (Theta (y 1)) := by
    intro y hy
    have h1 := (mem_ker_fI y).mp hy
    rw [Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.add_mul] at h1
    refine InC_of_tau (b' := Theta (-(y 0))) (Theta_mem _) (Theta_mem _) ?_
    rw [map_neg, eq_neg_iff_add_eq_zero, add_comm]
    exact mul_cM_eq_zero h1
  -- the two syzygies
  have hx0 : (![-mm 1, mm 0] : Fin 2 → R_86) ∈ LinearMap.ker fI := by
    rw [mem_ker_fI]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, Theta_mm, pow_zero, one_smul,
      pow_one, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, neg_add_cancel]
  have hx1 : (![-mm 2, mm 1] : Fin 2 → R_86) ∈ LinearMap.ker fI := by
    rw [mem_ker_fI]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, Theta_mm, pow_one,
      Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two, neg_add_cancel]
  set x : Fin 2 → LinearMap.ker fI := ![⟨_, hx0⟩, ⟨_, hx1⟩] with hx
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
  have h0 := congrArg (fun z : LinearMap.ker fI => Theta ((z : Fin 2 → R_86) 1)) (hxa 0)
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

/-- `L = {g ∈ R : τ g ∈ R}`, a left ideal. -/
noncomputable def Lid : Submodule R_86 R_86 where
  carrier := {ℓ | ∃ r, Theta r = tau • Theta ℓ}
  add_mem' := by
    rintro x y ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨r + s, by rw [map_add, hr, hs, map_add, smul_add]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c x ⟨r, hr⟩
    exact ⟨c * r, by rw [map_mul, hr, smul_eq_mul, map_mul, Matrix.mul_smul]⟩

/-- **`L = R ∩ ker θ`.** -/
theorem mem_Lid_iff (ℓ : R_86) : ℓ ∈ Lid ↔ ab (Theta ℓ) = 0 := by
  refine ⟨fun ⟨r, hr⟩ ↦ ab_eq_zero_of_tau (Theta_mem ℓ) (Theta_mem r) hr.symm, fun h ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_Theta_tau_of_LGr (LGr_of_ab_eq_zero h)
  exact ⟨r, hr⟩

theorem LGr_of_mem_Lid {ℓ : R_86} (h : ℓ ∈ Lid) : LGr (Theta ℓ) :=
  LGr_of_ab_eq_zero ((mem_Lid_iff ℓ).mp h)

theorem Iid_le_Lid : Iid ≤ Lid := by
  rw [Iid, Submodule.span_le]
  rintro x (rfl | rfl)
  · exact ⟨mm 1, by rw [Theta_mm, Theta_mm, pow_zero, one_smul, pow_one]⟩
  · exact ⟨mm 2, by rw [Theta_mm, Theta_mm, pow_one, smul_smul, pow_two]⟩

/-- **The syzygy is `L`**: `(a₀, a₁) ↦ a₁`. -/
noncomputable def eK : LinearMap.ker fI ≃ₗ[R_86] Lid := by
  refine LinearEquiv.ofBijective
    (LinearMap.codRestrict Lid ((LinearMap.proj 1).comp (LinearMap.ker fI).subtype) ?_) ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    have h := (mem_ker_fI a).mp ha
    rw [syz_eq] at h
    refine ⟨-a 0, ?_⟩
    rw [map_neg, neg_eq_iff_eq_neg, ← sub_eq_zero, sub_neg_eq_add]
    exact mul_cM_eq_zero h
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have h1 : a 1 = b 1 := congrArg Subtype.val hab
    have ha' := (mem_ker_fI a).mp ha
    have hb' := (mem_ker_fI b).mp hb
    rw [syz_eq] at ha' hb'
    have h0 : a 0 = b 0 := by
      apply Theta_injective
      have e1 := mul_cM_eq_zero ha'
      have e2 := mul_cM_eq_zero hb'
      rw [h1] at e1
      rw [eq_neg_of_add_eq_zero_left e1, eq_neg_of_add_eq_zero_left e2]
    refine Subtype.ext (funext fun i ↦ ?_)
    fin_cases i
    · exact h0
    · exact h1
  · rintro ⟨ℓ, r, hr⟩
    refine ⟨⟨![-r, ℓ], ?_⟩, ?_⟩
    · rw [mem_ker_fI, syz_eq]
      simp [hr]
    · rfl

/-- The basis elements `c · nf k` of `L / I`. -/
noncomputable def mJ (k : Jn) : R_86 :=
  (A0_le_range (A0.mul_mem cM_mem0 (nf_mem k.val))).choose

theorem Theta_mJ (k : Jn) : Theta (mJ k) = cM * nf k.val :=
  (A0_le_range (A0.mul_mem cM_mem0 (nf_mem k.val))).choose_spec

theorem mJ_mem (k : Jn) : mJ k ∈ Lid := by
  obtain ⟨r, hr⟩ := A0_le_range (tau_smul_Cid (mem_Cid A0.one_mem (nf_mem k.val)))
  exact ⟨r, by rw [hr, Theta_mJ, Matrix.one_mul]⟩

/-- `Θ(P)`-membership of a matrix. -/
def InIM (P : Submodule R_86 R_86) (z : M2P) : Prop := ∃ ℓ ∈ P, Theta ℓ = z

theorem InIM.add {P : Submodule R_86 R_86} {x y : M2P} (hx : InIM P x) (hy : InIM P y) :
    InIM P (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, P.add_mem ha hb, map_add _ _ _⟩

theorem InIM.qsmul {P : Submodule R_86 R_86} {x : M2P} (hx : InIM P x) (q : ℚ) :
    InIM P (q • x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨ratR q * a, P.smul_mem _ ha, by
    rw [map_mul, Theta_ratR, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]⟩

theorem InIM.mul_left {P : Submodule R_86 R_86} {w : M2P} (hw : InIM P w) {y : M2P}
    (hy : y ∈ Theta.range) : InIM P (y * w) := by
  obtain ⟨a, ha, rfl⟩ := hw
  obtain ⟨r, rfl⟩ := hy
  exact ⟨r * a, P.smul_mem r ha, map_mul _ _ _⟩

theorem InIM_evT_mul {P : Submodule R_86 R_86} (p : Polynomial M2P) (w : M2P)
    (h : ∀ n, InIM P (tv ^ n • (p.coeff n * w))) : InIM P (evT p * w) := by
  classical
  rw [evT_eq_sum, Finset.sum_mul]
  choose ℓ hℓ hℓe using h
  refine ⟨∑ n ∈ p.support, ℓ n, P.sum_mem fun n _ ↦ hℓ n, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [hℓe, Matrix.smul_mul]

theorem InIM_of_eq {P : Submodule R_86 R_86} {ℓ : R_86} (h : InIM P (Theta ℓ)) : ℓ ∈ P := by
  obtain ⟨a, ha, he⟩ := h
  rwa [← Theta_injective he]

/-- **`L · c nf_k ⊆ I`.** -/
theorem mul_mJ_mem {ℓ : R_86} (hℓ : ℓ ∈ Lid) (k : Jn) : ℓ * mJ k ∈ Iid := by
  obtain ⟨p, hp, hpc⟩ := LGr_of_mem_Lid hℓ
  refine InIM_of_eq ?_
  rw [map_mul, Theta_mJ, ← hp]
  refine InIM_evT_mul p _ fun n ↦ ?_
  obtain ⟨y, hyC, hye, hyo⟩ := Cid_mul_cnf (hpc n).2 k
  have hyW : y ∈ Wd n := by
    cases n with
    | zero => exact Cid_le hyC
    | succ n => exact hyo (hpc (n + 1)).1
  obtain ⟨r, hr⟩ := tv_smul_mem_range hyW
  refine ⟨r * mm 0, Iid.smul_mem r (Submodule.subset_span (by simp)), ?_⟩
  rw [map_mul, hr, Theta_mm, pow_zero, one_smul, hye, Matrix.smul_mul]

/-- `tⁿ (Wd n c + Wd n τc + ∑ Wd n c nf_k) ⊆ Θ(I + ∑ R c nf_k)`. -/
theorem InIM_Gsp {n : ℕ} {z : M2P} (hz : z ∈ Gsp (Wd n)) :
    InIM (Iid ⊔ Submodule.span R_86 (Set.range mJ)) (tv ^ n • z) := by
  set P := Iid ⊔ Submodule.span R_86 (Set.range mJ)
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨y, hy, hxy | hxy | ⟨k, hxy⟩⟩ := hx <;> rw [hxy, ← Matrix.smul_mul] <;>
        refine InIM.mul_left ?_ (tv_smul_mem_range hy)
      · exact ⟨mm 0, Submodule.mem_sup_left (Submodule.subset_span (by simp)), by
          rw [Theta_mm, pow_zero, one_smul]⟩
      · exact ⟨mm 1, Submodule.mem_sup_left (Submodule.subset_span (by simp)), by
          rw [Theta_mm, pow_one]⟩
      · exact ⟨mJ k, Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩), Theta_mJ k⟩
  | zero => exact ⟨0, P.zero_mem, by simp⟩
  | add x y _ _ hx hy => rw [smul_add]; exact hx.add hy
  | smul r x _ hx => rw [smul_comm]; exact hx.qsmul r

/-- **The `c nf_k` span `L` modulo `I`.** -/
theorem Lid_le : Lid ≤ Iid ⊔ Submodule.span R_86 (Set.range mJ) := by
  intro ℓ hℓ
  obtain ⟨p, hp, hpc⟩ := LGr_of_mem_Lid hℓ
  refine InIM_of_eq ?_
  rw [← hp, ← Matrix.mul_one (evT p)]
  refine InIM_evT_mul p 1 fun n ↦ ?_
  rw [Matrix.mul_one]
  refine InIM_Gsp ?_
  cases n with
  | zero => exact Cid_le_Gsp (hpc 0).2
  | succ n => exact mem_Gsp_om (hpc (n + 1)).2 (hpc (n + 1)).1

/-- **Independence of the `c nf_k` modulo `I`, over `R / L`.** -/
theorem mem_Lid_of_sum (r : Jn →₀ R_86) (h : (r.sum fun j a ↦ a * mJ j) ∈ Iid) (j : Jn) :
    r j ∈ Lid := by
  classical
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h
  have h1 := congrArg Theta hab
  simp only [smul_eq_mul, map_add, map_mul, Theta_mm, pow_zero, one_smul, pow_one, Finsupp.sum,
    map_sum, Theta_mJ] at h1
  have h2 : (∑ k ∈ r.support, Theta (r k) * sig (nf k.val) - (Theta a + tau • Theta b)) * cM =
      0 := by
    rw [Matrix.sub_mul, ← syz_eq, h1, Finset.sum_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_assoc, ← cM_mul_eq (mem_A (nf_mem k.val))]
  have h3 := sub_eq_zero.mp (mul_cM_eq_zero h2)
  by_cases hj : j ∈ r.support
  · exact (mem_Lid_iff _).mpr (ab_eq_zero_of_sum r.support (fun k ↦ Theta (r k))
      (fun k ↦ Theta_mem _) (Theta_mem a) (Theta_mem b) h3 j hj)
  · rw [Finsupp.notMem_support_iff.mp hj]; exact Lid.zero_mem

end R_86.SS

open R_86 R_86.SS in
/-- **`DIM_000005` for `RING_000086`: weak global dimension `∞`** (Small–Stafford's template). -/
@[dart_ring_fact]
theorem R_86_weakGlobalDim_eq : weakGlobalDim R_86 = ⊤ :=
  SmallStafford.weakGlobalDim_eq_top_of_smallStafford Iid Lid Iid_le_Lid
    (isFlat_of_projective _) fI fI_surjective eK
    (fun h ↦ not_isFlat_ker_fI (h.of_linearEquiv eK.symm)) mJ mJ_mem
    (fun _ hℓ k ↦ mul_mJ_mem hℓ k) Lid_le mem_Lid_of_sum

/-- **`DIM_000004` (left) for `RING_000086`: `l.gl.dim R = ∞`.** -/
@[dart_ring_fact]
theorem R_86_globalDimension_eq : globalDimension.{0} R_86 = ⊤ :=
  top_le_iff.mp (R_86_weakGlobalDim_eq ▸ weakGlobalDim_le_globalDimension R_86)

/-- **`DIM_000004` (right) for `RING_000086`: `r.gl.dim R = ∞`.** -/
@[dart_ring_fact]
theorem R_86_globalDimension_op_eq : globalDimension.{0} R_86ᵐᵒᵖ = ⊤ :=
  top_le_iff.mp (R_86_weakGlobalDim_eq ▸ weakGlobalDim_le_globalDimension_op R_86)

/-- `w.gl.dim R ≥ 3`. -/
theorem three_le_weakGlobalDim_R_86 : 3 ≤ weakGlobalDim R_86 := by
  rw [R_86_weakGlobalDim_eq]; exact le_top

/-- `l.gl.dim R ≥ 3`. -/
theorem three_le_globalDimension_R_86 : 3 ≤ globalDimension.{0} R_86 := by
  rw [R_86_globalDimension_eq]; exact le_top

/-- `r.gl.dim R ≥ 3`. -/
theorem three_le_globalDimension_R_86_op : 3 ≤ globalDimension.{0} R_86ᵐᵒᵖ := by
  rw [R_86_globalDimension_op_eq]; exact le_top

end DartLean
