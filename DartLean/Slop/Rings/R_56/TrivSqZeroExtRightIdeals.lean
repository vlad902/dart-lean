module

public import DartLean.Slop.Idealization.TrivialExtension
public import DartLean.Slop.RingProperties.P_106.Def

@[expose] public section

/-! # Right ideals of a trivial extension `T(R, W)` by a simple right module

Setting of `DartLean/Slop/Idealization/TrivialExtension.lean`: `W` an `(R, R)`-bimodule, simple as a right
`R`-module and faithful as a left `R`-module.  Every nonzero right ideal of `T(R, W)` contains
`0 ⊕ W` (N&Y's Claim 2, `sqZero_le_of_ne_bot`), so it is `I₀ ⊕ W` for the right ideal
`I₀ = {r | (r, 0) ∈ I}` of `R`.  From this:

* `isPrincipalIdealRing_op_trivSqZeroExt`: if `R` is a right PIR, so is `T(R, W)`
  (`I₀ ⊕ W = (g, 0) T(R, W)` for `I₀ = gR`, `g ≠ 0`, since `gW = W`; `0 ⊕ W = (0, w) T(R, W)`);
* `P_106_toPred_op_trivSqZeroExt`: if moreover `W_R` is injective, `T(R, W)` is right
  Ikeda–Nakayama: `l(I₀ ⊕ W) = 0 ⊕ ann_W(I₀)`, and injectivity of `W_R` gives
  `ann_W(I₀ ∩ I₀') = ann_W(I₀) + ann_W(I₀')`.

Also `isPrincipalIdealRing_of_mul_central_unit_mem_range`, the PIR analogue of
`isNoetherianRing_of_mul_central_unit_mem_range`.
-/

namespace DartLean

universe u

open TrivSqZeroExt MulOpposite

/-- **Left PIR passes to central localizations.**  If every `t ∈ T` becomes, after multiplying by
some central unit `u`, an element of the image of a ring hom `φ : A →+* T` from a left principal
ideal ring, then `T` is a left principal ideal ring: `J = φ(φ⁻¹ J) T`. -/
theorem isPrincipalIdealRing_of_mul_central_unit_mem_range {A T : Type*} [Ring A] [Ring T]
    [IsPrincipalIdealRing A] (φ : A →+* T)
    (h : ∀ t : T, ∃ u v : T, v * u = 1 ∧ (∀ z, u * z = z * u) ∧ t * u ∈ φ.range) :
    IsPrincipalIdealRing T := by
  refine ⟨fun J => ?_⟩
  have hJ : J = Ideal.map φ (Ideal.comap φ J) := by
    refine le_antisymm (fun y hy => ?_) Ideal.map_comap_le
    obtain ⟨u, v, hvu, hu, a, ha⟩ := h y
    have haJ : a ∈ Ideal.comap φ J := by
      rw [Ideal.mem_comap, ha, ← hu]
      exact Ideal.mul_mem_left J u hy
    have hm : φ a ∈ Ideal.map φ (Ideal.comap φ J) := Ideal.mem_map_of_mem φ haJ
    have hy' : y = v * φ a := by rw [ha, ← hu, ← mul_assoc, hvu, one_mul]
    rw [hy']
    exact Ideal.mul_mem_left _ v hm
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.comap φ J)).principal
  refine ⟨φ g, ?_⟩
  rw [hJ, hg]
  change Ideal.map φ (Ideal.span {g}) = Ideal.span {φ g}
  rw [Ideal.map_span, Set.image_singleton]

section RightIdeals

variable {R W : Type u} [Ring R] [AddCommGroup W] [Module R W] [Module Rᵐᵒᵖ W]
  [SMulCommClass R Rᵐᵒᵖ W]

variable (R W) in
/-- `r ↦ (r, 0)`, read in the opposite rings. -/
def inlOp : Rᵐᵒᵖ →+* (TrivSqZeroExt R W)ᵐᵒᵖ where
  toFun r := op (inl r.unop)
  map_one' := rfl
  map_mul' x y := unop_injective (by simp [inl_mul])
  map_zero' := by simp
  map_add' x y := by simp [inl_add]

omit [SMulCommClass R Rᵐᵒᵖ W] in
@[simp] theorem inlOp_apply (r : Rᵐᵒᵖ) : inlOp R W r = op (inl r.unop) := rfl

/-- **N&Y Claim 2 for left ideals of `T(R, W)ᵐᵒᵖ`**: a nonzero one contains every `(0, w)`. -/
theorem op_inr_mem_of_ne_bot [FaithfulSMul R W] (hW : IsSimpleModule Rᵐᵒᵖ W)
    {K : Ideal (TrivSqZeroExt R W)ᵐᵒᵖ} (hK : K ≠ ⊥) (w : W) : op (inr w) ∈ K := by
  have hK' : unopIdeal K ≠ ⊥ := by
    intro h
    apply hK
    rw [eq_bot_iff]
    intro x hx
    have hx' : x.unop ∈ unopIdeal K := by simpa using hx
    rw [h, Submodule.mem_bot] at hx'
    rw [Submodule.mem_bot, ← op_unop x, hx', op_zero]
  have := sqZero_le_of_ne_bot hW hK' (inr_mem_sqZero w)
  simpa using this

/-- An element of a nonzero left ideal of `T(R, W)ᵐᵒᵖ` has its `R`-part in it too. -/
theorem inlOp_fst_mem_of_ne_bot [FaithfulSMul R W] (hW : IsSimpleModule Rᵐᵒᵖ W)
    {K : Ideal (TrivSqZeroExt R W)ᵐᵒᵖ} (hK : K ≠ ⊥) {x : (TrivSqZeroExt R W)ᵐᵒᵖ} (hx : x ∈ K) :
    inlOp R W (op x.unop.fst) ∈ K := by
  have hsplit : inlOp R W (op x.unop.fst) = x - op (inr x.unop.snd) := by
    apply unop_injective
    simp only [inlOp_apply, unop_op, unop_sub]
    ext <;> simp
  rw [hsplit]
  exact K.sub_mem hx (op_inr_mem_of_ne_bot hW hK _)

/-- **`T(R, W)` is a right PIR when `R` is**, for `W` simple on the right and faithful on the
left. -/
theorem isPrincipalIdealRing_op_trivSqZeroExt [IsPrincipalIdealRing Rᵐᵒᵖ] [FaithfulSMul R W]
    (hW : IsSimpleModule Rᵐᵒᵖ W) : IsPrincipalIdealRing (TrivSqZeroExt R W)ᵐᵒᵖ := by
  classical
  refine ⟨fun K => ?_⟩
  by_cases hK : K = ⊥
  · rw [hK]; exact bot_isPrincipal
  have hJ := op_inr_mem_of_ne_bot hW hK
  obtain ⟨g₀, hg₀⟩ := (IsPrincipalIdealRing.principal (Ideal.comap (inlOp R W) K)).principal
  have hmem₀ : ∀ r : Rᵐᵒᵖ, inlOp R W r ∈ K ↔ ∃ c : Rᵐᵒᵖ, c * g₀ = r := by
    intro r
    rw [← Ideal.mem_comap, hg₀]
    exact Ideal.mem_span_singleton'
  by_cases hg : g₀ = 0
  · -- `K ⊆ 0 ⊕ W`, so `K = 0 ⊕ W = (0, w₀) T(R, W)`
    have hnt := IsSimpleModule.nontrivial Rᵐᵒᵖ W
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    have hspan : Submodule.span Rᵐᵒᵖ {w₀} = ⊤ :=
      (hW.eq_bot_or_eq_top _).resolve_left fun h =>
        hw₀ (Submodule.span_singleton_eq_bot.mp h)
    refine ⟨op (inr w₀), le_antisymm (fun y hy => ?_)
      ((Ideal.span_singleton_le_iff_mem K).mpr (hJ w₀))⟩
    obtain ⟨c, hc⟩ := (hmem₀ _).mp (inlOp_fst_mem_of_ne_bot hW hK hy)
    have hy0 : y.unop.fst = 0 := by
      have := congrArg unop hc
      simpa [hg] using this.symm
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := y.unop.snd))
    refine Ideal.mem_span_singleton'.mpr ⟨op (inl d.unop), unop_injective ?_⟩
    simp only [unop_mul, unop_op, inr_mul, fst_inl, op_unop, hd]
    ext
    · simp [hy0]
    · simp
  · -- `K = (g, 0) T(R, W)` with `I₀ = g R`
    refine ⟨inlOp R W g₀, le_antisymm (fun y hy => ?_)
      ((Ideal.span_singleton_le_iff_mem K).mpr ((hmem₀ g₀).mpr ⟨1, one_mul _⟩))⟩
    obtain ⟨c, hc⟩ := (hmem₀ _).mp (inlOp_fst_mem_of_ne_bot hW hK hy)
    have hg' : g₀.unop ≠ 0 := fun h => hg (unop_injective (by simpa using h))
    obtain ⟨e, he⟩ := smul_surjective hW hg' y.unop.snd
    refine Ideal.mem_span_singleton'.mpr ⟨op (inl c.unop + inr e), unop_injective ?_⟩
    simp only [unop_mul, unop_op, inlOp_apply]
    ext
    · have := congrArg unop hc
      simpa using this
    · simp [he]

/-- **`T(R, W)` is right Ikeda–Nakayama** when `W_R` is simple and injective (Baer) and `_R W` is
faithful: `P_106` holds for `T(R, W)ᵐᵒᵖ`. -/
theorem P_106_toPred_op_trivSqZeroExt [FaithfulSMul R W] (hW : IsSimpleModule Rᵐᵒᵖ W)
    (hBaer : Module.Baer Rᵐᵒᵖ W) : P_106.toPred (TrivSqZeroExt R W)ᵐᵒᵖ := by
  intro B C a
  constructor
  swap
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [Submodule.mem_inf] at hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]
  intro h
  by_cases hB : B = ⊥
  · refine ⟨a, 0, fun x hx => ?_, fun x _ => mul_zero x, (add_zero a).symm⟩
    rw [hB, Submodule.mem_bot] at hx
    rw [hx, zero_mul]
  by_cases hC : C = ⊥
  · refine ⟨0, a, fun x _ => mul_zero x, fun x hx => ?_, (zero_add a).symm⟩
    rw [hC, Submodule.mem_bot] at hx
    rw [hx, zero_mul]
  -- `a = (0, a₂)`
  have ha1 : a.unop.fst = 0 := by
    by_contra hne
    obtain ⟨w, hw⟩ := exists_smul_ne_zero (W := W) hne
    have hx : op (inr w : TrivSqZeroExt R W) ∈ B ⊓ C :=
      Submodule.mem_inf.mpr ⟨op_inr_mem_of_ne_bot hW hB w, op_inr_mem_of_ne_bot hW hC w⟩
    have := congrArg (fun z => z.unop.snd) (h _ hx)
    simp only [unop_mul, unop_op, mul_inr, snd_inr, unop_zero, snd_zero] at this
    exact hw this
  set a₂ := a.unop.snd with ha₂
  have haeq : a = op (inr a₂) := by
    apply unop_injective
    ext <;> simp [ha1, ha₂]
  -- the right ideals `I₀`, `I₀'` of `R`
  set I₀ := Ideal.comap (inlOp R W) B
  set I₀' := Ideal.comap (inlOp R W) C
  have hkill : ∀ r : Rᵐᵒᵖ, r ∈ I₀ → r ∈ I₀' → r • a₂ = 0 := by
    intro r hr hr'
    have hx : inlOp R W r ∈ B ⊓ C := Submodule.mem_inf.mpr ⟨hr, hr'⟩
    have := congrArg (fun z => z.unop.snd) (h _ hx)
    rw [haeq] at this
    simpa [inr_mul] using this
  -- `ψ : I₀ + I₀' → W`, `x + x' ↦ x • a₂`, via `I₀ × I₀'`
  set Φ : (I₀ × I₀') →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := I₀.subtype.coprod I₀'.subtype with hΦ
  set ψ₀ : (I₀ × I₀') →ₗ[Rᵐᵒᵖ] W :=
    ((LinearMap.toSpanSingleton Rᵐᵒᵖ W a₂) ∘ₗ I₀.subtype) ∘ₗ LinearMap.fst Rᵐᵒᵖ I₀ I₀' with hψ₀
  have hψ₀_apply : ∀ p : I₀ × I₀', ψ₀ p = (p.1 : Rᵐᵒᵖ) • a₂ := fun p => rfl
  have hle : LinearMap.ker Φ ≤ LinearMap.ker ψ₀ := by
    rintro ⟨x, x'⟩ hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hsum : (x : Rᵐᵒᵖ) + x' = 0 := hx
    rw [hψ₀_apply]
    have hx' : (x : Rᵐᵒᵖ) ∈ I₀' := by
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact I₀'.neg_mem x'.property
    exact hkill _ x.property hx'
  set ψ : LinearMap.range Φ →ₗ[Rᵐᵒᵖ] W :=
    ((LinearMap.ker Φ).liftQ ψ₀ hle) ∘ₗ Φ.quotKerEquivRange.symm.toLinearMap with hψ
  have hψ_apply : ∀ p : I₀ × I₀', ψ ⟨Φ p, ⟨p, rfl⟩⟩ = ψ₀ p := by
    intro p
    rw [hψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    erw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  obtain ⟨g, hg⟩ := hBaer (LinearMap.range Φ) ψ
  set v := g 1 with hv
  have hgv : ∀ r : Rᵐᵒᵖ, g r = r • v := by
    intro r
    rw [hv, ← map_smul, smul_eq_mul, mul_one]
  have hI₀ : ∀ r ∈ I₀, r • v = r • a₂ := by
    intro r hr
    have hmem : r ∈ LinearMap.range Φ := ⟨(⟨r, hr⟩, 0), by simp [hΦ]⟩
    rw [← hgv, hg r hmem]
    have : (⟨r, hmem⟩ : LinearMap.range Φ) = ⟨Φ (⟨r, hr⟩, 0), ⟨_, rfl⟩⟩ :=
      Subtype.ext (by simp [hΦ])
    rw [this, hψ_apply, hψ₀_apply]
  have hI₀' : ∀ r ∈ I₀', r • v = 0 := by
    intro r hr
    have hmem : r ∈ LinearMap.range Φ := ⟨(0, ⟨r, hr⟩), by simp [hΦ]⟩
    rw [← hgv, hg r hmem]
    have : (⟨r, hmem⟩ : LinearMap.range Φ) = ⟨Φ (0, ⟨r, hr⟩), ⟨_, rfl⟩⟩ :=
      Subtype.ext (by simp [hΦ])
    rw [this, hψ_apply, hψ₀_apply]
    simp
  refine ⟨op (inr (a₂ - v)), op (inr v), fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have hr : op x.unop.fst ∈ I₀ := inlOp_fst_mem_of_ne_bot hW hB hx
    apply unop_injective
    simp only [unop_mul, unop_op, inr_mul, unop_zero, smul_sub, hI₀ _ hr, sub_self, inr_zero]
  · have hr : op x.unop.fst ∈ I₀' := inlOp_fst_mem_of_ne_bot hW hC hx
    apply unop_injective
    simp only [unop_mul, unop_op, inr_mul, unop_zero, hI₀' _ hr, inr_zero]
  · rw [haeq, ← op_add, ← inr_add, sub_add_cancel]

end RightIdeals

end DartLean
