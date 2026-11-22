module

public import DartLean.Slop.Dimension.GlobalDimensionBounds
public import DartLean.Slop.Dimension.WeakGlobalDimFGIdeals
public import DartLean.Slop.Modules.FlatKernelNoncomm
public import DartLean.Slop.Idealization.TrivialExtension

@[expose] public section

/-! # Right global dimension `2` for a trivial extension of a right PID by a simple module

Setting: `R` a domain, `W` an `(R, R)`-bimodule on which every nonzero `c ∈ R` acts injectively
from the left, such that every `w ∈ W` is killed (on the right) by some nonzero element of `R`,
and `T = T(R, W)` a right principal ideal ring (e.g. `R` a right PIR and `W_R` simple and faithful
on the left, `isPrincipalIdealRing_op_trivSqZeroExt`).

* Every right ideal of `T` is principal, `x T`.  If
  `x = (c, m)` with `c ≠ 0`, then `t ↦ x t` is injective, so `x T ≅ T_T` is free.  If `x = (0, w)`,
  the kernel of `t ↦ x t` contains `(s, 0)` with `s ≠ 0`, `w s = 0`, so it is free, and
  `pd (x T) ≤ 1`.  Hence `r.gl.dim T ≤ 2` (`globalDimension_le_succ_of_forall_ideal`).
* `(0, w₀) T` is not projective: a splitting `σ` of `t ↦ (0, w₀) t` would give `e = σ (0, w₀)`
  with `w₀ e₁ = w₀` and `e₁ W = 0`, so `e₁ = 0` (faithfulness) and `w₀ = 0`.  So `r.gl.dim T = 2`.
* `weakGlobalDim T ≤ 2` from the right side (`weakGlobalDim_le_of_fg`), and the principal *left*
  ideal `T (r₀, 0)`, `r₀ ≠ 0`, `w₀ r₀ = 0`, is not flat: the relation `(0, w₀) · (r₀, 0) = 0` is
  not trivial (a trivialization `(r₀, 0) = Σ aⱼ cⱼ (r₀, 0)` with `w₀ aⱼ = 0` would give
  `Σ aⱼ cⱼ = 1`, so `w₀ = 0`).  So `weakGlobalDim T = 2`.
-/

namespace DartLean

universe u

open TrivSqZeroExt MulOpposite CategoryTheory

namespace R_56

variable {R W : Type u} [Ring R] [AddCommGroup W] [Module R W] [Module Rᵐᵒᵖ W]
  [SMulCommClass R Rᵐᵒᵖ W]

/-- `r ↦ r * x` from `T(R, W)ᵐᵒᵖ` onto the left ideal `span {x}`. -/
noncomputable def toSpan (x : (TrivSqZeroExt R W)ᵐᵒᵖ) :
    (TrivSqZeroExt R W)ᵐᵒᵖ →ₗ[(TrivSqZeroExt R W)ᵐᵒᵖ] Ideal.span {x} :=
  (LinearMap.toSpanSingleton _ _ x).codRestrict _ fun r =>
    Ideal.mul_mem_left _ r (Ideal.subset_span rfl)

theorem toSpan_apply (x r : (TrivSqZeroExt R W)ᵐᵒᵖ) : (toSpan x r : (TrivSqZeroExt R W)ᵐᵒᵖ) = r * x :=
  rfl

theorem toSpan_surjective (x : (TrivSqZeroExt R W)ᵐᵒᵖ) : Function.Surjective (toSpan x) := by
  rintro ⟨y, hy⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  exact ⟨r, rfl⟩

/-- A left ideal `span {x}` of `T(R, W)ᵐᵒᵖ` on which `toSpan x` is injective is projective. -/
theorem projective_span_of_injective {x : (TrivSqZeroExt R W)ᵐᵒᵖ}
    (h : Function.Injective (toSpan x)) :
    Module.Projective (TrivSqZeroExt R W)ᵐᵒᵖ (Ideal.span {x}) :=
  projective_of_linearEquiv (LinearEquiv.ofBijective (toSpan x) ⟨h, toSpan_surjective x⟩)

variable [IsDomain R]

/-- If `x = (c, m)` with `c ≠ 0` and `c` acts injectively on `W`, `t ↦ x t` is injective. -/
theorem toSpan_injective (hinj : ∀ c : R, c ≠ 0 → ∀ w : W, c • w = 0 → w = 0)
    {x : (TrivSqZeroExt R W)ᵐᵒᵖ} (hx : x.unop.fst ≠ 0) : Function.Injective (toSpan x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro r hr
  have h := congrArg (fun z : Ideal.span {x} => (z : (TrivSqZeroExt R W)ᵐᵒᵖ).unop) hr
  simp only [toSpan_apply, unop_mul, ZeroMemClass.coe_zero, unop_zero] at h
  have h1 := congrArg TrivSqZeroExt.fst h
  have h2 := congrArg TrivSqZeroExt.snd h
  simp only [fst_mul, fst_zero, snd_mul, snd_zero] at h1 h2
  have hs : r.unop.fst = 0 := (mul_eq_zero.mp h1).resolve_left hx
  rw [hs, op_zero, zero_smul, add_zero] at h2
  have hn := hinj _ hx _ h2
  apply unop_injective
  ext
  · simpa using hs
  · simpa using hn

/-- A left ideal of `T(R, W)ᵐᵒᵖ` containing an element with nonzero `R`-part is projective. -/
theorem projective_of_exists_fst_ne_zero [IsPrincipalIdealRing (TrivSqZeroExt R W)ᵐᵒᵖ]
    (hinj : ∀ c : R, c ≠ 0 → ∀ w : W, c • w = 0 → w = 0)
    (K : Ideal (TrivSqZeroExt R W)ᵐᵒᵖ) (hK : ∃ y ∈ K, y.unop.fst ≠ 0) :
    Module.Projective (TrivSqZeroExt R W)ᵐᵒᵖ K := by
  obtain ⟨y, hyK, hy⟩ := hK
  have hfg : (K : Submodule (TrivSqZeroExt R W)ᵐᵒᵖ (TrivSqZeroExt R W)ᵐᵒᵖ).IsPrincipal :=
    IsPrincipalIdealRing.principal _
  obtain ⟨x, hx⟩ := hfg.principal
  have hKx : K = Ideal.span {x} := hx
  subst hKx
  have hxfst : x.unop.fst ≠ 0 := by
    intro h0
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hyK
    apply hy
    simp [h0]
  exact projective_span_of_injective (toSpan_injective hinj hxfst)

variable [IsPrincipalIdealRing (TrivSqZeroExt R W)ᵐᵒᵖ]

/-- **Every left ideal of `T(R, W)ᵐᵒᵖ` (right ideal of `T(R, W)`) has `pd ≤ 1`.** -/
theorem hasProjectiveDimensionLE_one_ideal
    (hinj : ∀ c : R, c ≠ 0 → ∀ w : W, c • w = 0 → w = 0)
    (hann : ∀ w : W, ∃ s : R, s ≠ 0 ∧ op s • w = 0)
    (K : Ideal (TrivSqZeroExt R W)ᵐᵒᵖ) :
    HasProjectiveDimensionLE (ModuleCat.of (TrivSqZeroExt R W)ᵐᵒᵖ K) 1 := by
  obtain ⟨x, hx⟩ := (IsPrincipalIdealRing.principal
    (K : Submodule (TrivSqZeroExt R W)ᵐᵒᵖ (TrivSqZeroExt R W)ᵐᵒᵖ)).principal
  have hKx : K = Ideal.span {x} := hx
  subst hKx
  by_cases hxfst : x.unop.fst ≠ 0
  · have := projective_span_of_injective (toSpan_injective hinj hxfst)
    exact hasProjectiveDimensionLE_one_of_projective _
  push Not at hxfst
  obtain ⟨s, hs0, hs⟩ := hann x.unop.snd
  set L : Ideal (TrivSqZeroExt R W)ᵐᵒᵖ := LinearMap.ker (toSpan x) with hL
  have hLproj : Module.Projective (TrivSqZeroExt R W)ᵐᵒᵖ L := by
    refine projective_of_exists_fst_ne_zero hinj L ⟨op (inl s), ?_, by simpa using hs0⟩
    rw [hL, LinearMap.mem_ker]
    apply Subtype.ext
    rw [toSpan_apply]
    apply unop_injective
    have hxe : x.unop = inr x.unop.snd := by ext <;> simp [hxfst]
    simp only [unop_mul, unop_op, ZeroMemClass.coe_zero, unop_zero]
    rw [hxe, inr_mul_inl, hs, inr_zero]
  exact hasProjectiveDimensionLE_one_of_exact L.subtype (toSpan x)
    (LinearMap.exact_subtype_ker_map _) (Submodule.injective_subtype _) (toSpan_surjective x)

end R_56

open R_56

section Main

variable {R W : Type u} [Ring R] [AddCommGroup W] [Module R W] [Module Rᵐᵒᵖ W]
  [SMulCommClass R Rᵐᵒᵖ W]

/-- **`(0, w₀) T(R, W)` is not projective** when `W` is a faithful left `R`-module and `w₀ ≠ 0`. -/
theorem not_projective_span_inr [FaithfulSMul R W] {w₀ : W} (hw₀ : w₀ ≠ 0) :
    ¬ Module.Projective (TrivSqZeroExt R W)ᵐᵒᵖ
      (Ideal.span {op (inr w₀ : TrivSqZeroExt R W)}) := by
  intro hP
  set x : (TrivSqZeroExt R W)ᵐᵒᵖ := op (inr w₀) with hxdef
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (toSpan x) LinearMap.id
    (toSpan_surjective x)
  have hσx : ∀ z, toSpan x (σ z) = z := fun z => LinearMap.congr_fun hσ z
  set e := σ ⟨x, Ideal.subset_span rfl⟩ with he
  have h1 : e * x = x := congrArg Subtype.val (hσx ⟨x, Ideal.subset_span rfl⟩)
  have h1' := congrArg (fun z : (TrivSqZeroExt R W)ᵐᵒᵖ => z.unop.snd) h1
  simp only [unop_mul, hxdef, unop_op, inr_mul, snd_inr] at h1'
  have h2 : ∀ v : W, e.unop.fst • v = 0 := by
    intro v
    have hz : (op (inr v : TrivSqZeroExt R W)) • (⟨x, Ideal.subset_span rfl⟩ : Ideal.span {x}) =
        0 := by
      apply Subtype.ext
      apply unop_injective
      simp [hxdef]
    have := congrArg (fun z : (TrivSqZeroExt R W)ᵐᵒᵖ => z.unop.snd)
      ((map_smul σ _ _).symm.trans (congrArg σ hz) |>.trans (map_zero σ))
    simpa [smul_eq_mul] using this
  have he0 : e.unop.fst = 0 :=
    eq_of_smul_eq_smul (M := R) (α := W) fun v => by rw [h2 v, zero_smul]
  rw [he0, op_zero, zero_smul] at h1'
  exact hw₀ h1'.symm

variable [IsDomain R] [IsPrincipalIdealRing (TrivSqZeroExt R W)ᵐᵒᵖ] [FaithfulSMul R W]

/-- **The right global dimension of `T(R, W)` is `2`.** -/
theorem globalDimension_op_trivSqZeroExt_eq_two
    (hinj : ∀ c : R, c ≠ 0 → ∀ w : W, c • w = 0 → w = 0)
    (hann : ∀ w : W, ∃ s : R, s ≠ 0 ∧ op s • w = 0) {w₀ : W} (hw₀ : w₀ ≠ 0) :
    globalDimension.{u} (TrivSqZeroExt R W)ᵐᵒᵖ = 2 :=
  globalDimension_eq_two _ (hasProjectiveDimensionLE_one_ideal hinj hann)
    (not_projective_span_inr hw₀)

omit [FaithfulSMul R W] in
/-- `weakGlobalDim T(R, W) ≤ 2`, from the right ideals. -/
theorem weakGlobalDim_trivSqZeroExt_le_two
    (hinj : ∀ c : R, c ≠ 0 → ∀ w : W, c • w = 0 → w = 0)
    (hann : ∀ w : W, ∃ s : R, s ≠ 0 ∧ op s • w = 0) :
    weakGlobalDim (TrivSqZeroExt R W) ≤ 2 := by
  have := WeakGlobalDimFG.weakGlobalDim_le_of_fg (R := TrivSqZeroExt R W) 2 fun I _ =>
    hasProjectiveDimensionLE_quotient_succ I 1 (hasProjectiveDimensionLE_one_ideal hinj hann I)
  exact_mod_cast this

omit [IsPrincipalIdealRing (TrivSqZeroExt R W)ᵐᵒᵖ] [FaithfulSMul R W] in
/-- **The left ideal `T(R, W) (r₀, 0)` is not flat** when `w₀ r₀ = 0` with `w₀ ≠ 0`, `r₀ ≠ 0`. -/
theorem not_isFlat_span_inl {w₀ : W} (hw₀ : w₀ ≠ 0) {r₀ : R} (hr₀ : r₀ ≠ 0)
    (h : op r₀ • w₀ = 0) :
    ¬ IsFlat (TrivSqZeroExt R W) (Ideal.span {(inl r₀ : TrivSqZeroExt R W)}) := by
  intro hF
  set I := Ideal.span {(inl r₀ : TrivSqZeroExt R W)}
  have hmem : (inl r₀ : TrivSqZeroExt R W) ∈ I := Ideal.subset_span rfl
  have hrel : ∑ i : Fin 1, (fun _ => (inr w₀ : TrivSqZeroExt R W)) i •
      (fun _ => (⟨inl r₀, hmem⟩ : I)) i = 0 := by
    apply Subtype.ext
    simp [inr_mul_inl, h]
  obtain ⟨k, a, y, hxa, ha⟩ := hF hrel
  have hy : ∀ j, ∃ c : TrivSqZeroExt R W, c * inl r₀ = (y j : TrivSqZeroExt R W) := fun j =>
    Ideal.mem_span_singleton'.mp (y j).property
  choose c hc using hy
  have hfst := congrArg (fun z : I => (z : TrivSqZeroExt R W).fst) (hxa 0)
  simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, fst_inl, fst_sum, ← hc,
    fst_mul] at hfst
  have hu : (∑ j, (a 0 j).fst * (c j).fst) = 1 := by
    have hur : (∑ j, (a 0 j).fst * (c j).fst) * r₀ = r₀ := by
      rw [Finset.sum_mul]
      simp only [mul_assoc]
      exact hfst.symm
    have : (1 - ∑ j, (a 0 j).fst * (c j).fst) * r₀ = 0 := by
      rw [sub_mul, one_mul, hur, sub_self]
    have := (mul_eq_zero.mp this).resolve_right hr₀
    exact (sub_eq_zero.mp this).symm
  have hkill : ∀ j, op (a 0 j).fst • w₀ = 0 := by
    intro j
    have := congrArg TrivSqZeroExt.snd (ha j)
    simpa [inr_mul] using this
  apply hw₀
  have : op (∑ j, (a 0 j).fst * (c j).fst) • w₀ = 0 := by
    rw [show op (∑ j, (a 0 j).fst * (c j).fst) = ∑ j, op ((a 0 j).fst * (c j).fst) from
      map_sum (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ) _ _, Finset.sum_smul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [op_mul, mul_smul, hkill, smul_zero]
  rwa [hu, op_one, one_smul] at this

omit [FaithfulSMul R W] in
/-- **The weak global dimension of `T(R, W)` is `2`.** -/
theorem weakGlobalDim_trivSqZeroExt_eq_two
    (hinj : ∀ c : R, c ≠ 0 → ∀ w : W, c • w = 0 → w = 0)
    (hann : ∀ w : W, ∃ s : R, s ≠ 0 ∧ op s • w = 0) {w₀ : W} (hw₀ : w₀ ≠ 0) {r₀ : R}
    (hr₀ : r₀ ≠ 0) (h : op r₀ • w₀ = 0) :
    weakGlobalDim (TrivSqZeroExt R W) = 2 :=
  le_antisymm (weakGlobalDim_trivSqZeroExt_le_two hinj hann)
    (two_le_of_not_le_one fun h1 =>
      not_isFlat_span_inl hw₀ hr₀ h (isFlat_ideal_of_weakGlobalDim_le_one h1 _))

end Main

end DartLean
