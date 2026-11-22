module

public import DartLean.Slop.Rings.R_115.DischingerMullerRing
public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

namespace DartLean

namespace R_115

open _root_.TrivSqZeroExt SkewInversePoly LeftSkewPowerSeries

variable (prm : R_115.Param.{u})

local notation "Tg" => TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)

/-- `X⁻ⁱ d · X = X⁻⁽ⁱ⁻¹⁾ β(d)`; in particular every `X⁻ⁱu` with `u ∈ ker β` is killed by `X` on
the right (Dischinger–Müller (5)). -/
theorem rightAct_single_X_eq_zero {d : R_115.Coeffs prm} (hd : R_115.beta prm d = 0) (i : ℕ) :
    rightAct (single i d : R_115.Cogen prm) (monomial 1 1 : R_115.Series prm) = 0 := by
  ext m
  rw [coeff_rightAct_single, coeff_monomial, SkewInversePoly.coeff_zero]
  split_ifs with h1 h2
  · have : i - m = 1 := h2
    rw [this, mul_one, Function.iterate_one, hd]
  · rw [mul_zero, AlphaSection.iterate_map_zero]
  · rfl

/-- `(c X) · X⁻⁽ᵐ⁺¹⁾ d = X⁻ᵐ αᵐ(c) d`, Dischinger–Müller (4). -/
theorem leftAct_monomial_one_single (c d : R_115.Coeffs prm) (m : ℕ) :
    leftAct (monomial 1 c : R_115.Series prm) (single (m + 1) d : R_115.Cogen prm)
      = single m ((⇑(R_115.alpha prm))^[m] c * d) := by
  ext k
  rw [coeff_leftAct_single, coeff_single, coeff_monomial]
  by_cases hk : k = m
  · subst hk; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hk))]
    split_ifs with h1 h2
    · omega
    · rw [_root_.iterate_map_zero, zero_mul]
    · rfl

end R_115

open SkewInversePoly LeftSkewPowerSeries

open R_115 in
/-- **`RING_000115` is not left coherent** (`PROP_000087`, left side).  The principal left ideal
`R(X, 0)` is not finitely presented, because its left annihilator `0 ⋉ {e : eX = 0}` is not
finitely generated: it contains `(0, X⁻ⁱu)` for every `i` (`u ∈ ker β`, Dischinger–Müller (5)),
while the left `R`-action never raises the `X⁻¹`-degree (Dischinger–Müller (4)). -/
@[dart_ring_property]
theorem not_P_87_left_R_115 (prm : R_115.Param.{u}) : ¬ P_87.left (R_115 prm) := by
  change ¬ ∀ I : Ideal (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)), I.FG →
    Module.FinitePresentation (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)) I
  intro hcoh
  set g : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm) :=
    TrivSqZeroExt.inl (LeftSkewPowerSeries.monomial 1 1) with hgdef
  have hfp := hcoh (Ideal.span {g}) (Submodule.fg_span_singleton g)
  set φ : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm) →ₗ[TrivSqZeroExt (R_115.Series prm)
      (R_115.Cogen prm)] (Ideal.span ({g} : Set (TrivSqZeroExt (R_115.Series prm)
        (R_115.Cogen prm)))) :=
    (LinearMap.toSpanSingleton _ _ g).codRestrict _
      (fun r ↦ Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩) with hφ
  have hsurjφ : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨r, rfl⟩
  have hkerφ : LinearMap.ker φ = leftAnnihilator ({g} : Set (TrivSqZeroExt (R_115.Series prm)
      (R_115.Cogen prm))) := by
    ext r
    simp [hφ, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hfg := Module.FinitePresentation.fg_ker (R := TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))
    (M := TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)) (N := Ideal.span ({g} : Set (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)))) (h := hfp) φ hsurjφ
  rw [hkerφ] at hfg
  revert hfg
  rintro ⟨F, hF⟩
  obtain ⟨u, hu, hbu⟩ := R_115.exists_ker_beta prm
  set B := ∑ r ∈ F, (TrivSqZeroExt.snd r).bound with hB
  have hX0 : (LeftSkewPowerSeries.monomial 1 1 : R_115.Series prm) ≠ 0 := by
    intro h
    have := congrArg (fun s : R_115.Series prm => s.coeff 1) h
    simp at this
  have hann : ∀ r ∈ leftAnnihilator
      ({TrivSqZeroExt.inl (LeftSkewPowerSeries.monomial 1 1)} : Set (TrivSqZeroExt
        (R_115.Series prm) (R_115.Cogen prm))), TrivSqZeroExt.fst r = 0 := by
    intro r hr
    have h1 := congrArg TrivSqZeroExt.fst (hr _ rfl)
    rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hX0
  have key : ∀ r ∈ Submodule.span (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))
      (F : Set (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))),
      TrivSqZeroExt.fst r = 0 ∧ ∀ j, B < j → (TrivSqZeroExt.snd r).coeff j = 0 := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem x hx =>
      refine ⟨hann x (hF ▸ Submodule.subset_span hx), fun j hj => ?_⟩
      refine coeff_eq_zero_of_bound_lt (lt_of_le_of_lt ?_ hj)
      exact Finset.single_le_sum (f := fun r => (TrivSqZeroExt.snd r).bound)
        (fun _ _ => Nat.zero_le _) hx
    | zero => exact ⟨rfl, fun j _ => rfl⟩
    | add x y _ _ hx hy =>
      refine ⟨by rw [TrivSqZeroExt.fst_add, hx.1, hy.1, add_zero], fun j hj => ?_⟩
      rw [TrivSqZeroExt.snd_add, SkewInversePoly.coeff_add, hx.2 j hj, hy.2 j hj, add_zero]
    | smul a x _ hx =>
      refine ⟨by rw [smul_eq_mul, TrivSqZeroExt.fst_mul, hx.1, mul_zero], fun j hj => ?_⟩
      rw [smul_eq_mul, TrivSqZeroExt.snd_mul, hx.1, MulOpposite.op_zero, zero_smul, add_zero,
        smul_def]
      exact coeff_leftAct_eq_zero _ hx.2 hj
  have hmem : (TrivSqZeroExt.inr (single (B + 1) u) :
      TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)) ∈ leftAnnihilator
      ({TrivSqZeroExt.inl (LeftSkewPowerSeries.monomial 1 1)} : Set (TrivSqZeroExt
        (R_115.Series prm) (R_115.Cogen prm))) := by
    rintro x rfl
    rw [TrivSqZeroExt.inr_mul_inl]
    have := rightAct_single_X_eq_zero prm hbu (B + 1)
    refine TrivSqZeroExt.ext rfl ?_
    exact this
  rw [← hF] at hmem
  have := (key _ hmem).2 (B + 1) (Nat.lt_succ_self B)
  simp only [TrivSqZeroExt.snd_inr, coeff_single, ite_true] at this
  exact hu this

open R_115 in
/-- **`RING_000115` is not right coherent** (`PROP_000087`, right side).  Take `w = Y ∉ α(K)` and
the right ideal `I = (X, 0)R + (wX, 0)R`.  `X` and `wX` are right independent in `S` (`1, w` are
independent over `α(K)`), so the relation module of `(X, wX)` is
`{((0, e₁), (0, e₂)) : X e₁ + wX e₂ = 0}`, which contains `((0, -X⁻⁽ᵐ⁺¹⁾αᵐ(w)), (0, X⁻⁽ᵐ⁺¹⁾))` for
every `m` (Dischinger–Müller (4)); the right action never raises the `X⁻¹`-degree, so it is not
finitely generated and `I` is not finitely presented. -/
@[dart_ring_property]
theorem not_P_87_right_R_115 (prm : R_115.Param.{u}) : ¬ P_87.right (R_115 prm) := by
  change ¬ ∀ I : Ideal (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ, I.FG →
    Module.FinitePresentation (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ I
  intro h
  set w : R_115.Coeffs prm := HahnSeries.single (1 : ℤ) (1 : prm.L) with hw
  have hwα : w ∉ Set.range (R_115.alpha prm) := R_115.Y_notMem_range_alpha prm
  set a : (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ := MulOpposite.op (TrivSqZeroExt.inl (LeftSkewPowerSeries.monomial 1 1)) with ha
  set b : (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ := MulOpposite.op (TrivSqZeroExt.inl (LeftSkewPowerSeries.monomial 1 w)) with hb
  set I : Ideal (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ := Ideal.span {a, b}
  have hfp := h I (Submodule.fg_span (Set.toFinite _))
  set g : (Fin 2 → (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ) →ₗ[(TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ] (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ :=
    (LinearMap.proj (R := (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ) (φ := fun _ : Fin 2 => (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ) 0).smulRight a +
      (LinearMap.proj (R := (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ) (φ := fun _ : Fin 2 => (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ) 1).smulRight b with hg
  have hgv : ∀ v, g v = v 0 * a + v 1 * b := fun v => rfl
  have hgI : ∀ v, g v ∈ I := fun v => by
    rw [hgv]
    exact Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  set f := g.codRestrict I hgI
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hx
    exact ⟨![c, d], Subtype.ext (by simp [f, hgv])⟩
  have hker := Module.FinitePresentation.fg_ker (R := (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ) (M := Fin 2 → (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ) (N := I) (h := hfp) f hsurj
  rw [LinearMap.ker_codRestrict] at hker
  obtain ⟨F, hF⟩ := hker
  -- elements of the kernel have zero `S`-components
  have hindep : ∀ v ∈ LinearMap.ker g, ∀ i, (MulOpposite.unop (v i)).fst = 0 := by
    intro v hv
    rw [LinearMap.mem_ker, hgv] at hv
    have h1 := congrArg (fun y : (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ => (MulOpposite.unop y).fst) hv
    simp only [MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_op,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
      MulOpposite.unop_zero, TrivSqZeroExt.fst_zero, ha, hb] at h1
    set s1 := (MulOpposite.unop (v 0)).fst
    set s2 := (MulOpposite.unop (v 1)).fst
    have hc : ∀ k, s1.coeff k = 0 ∧ s2.coeff k = 0 := by
      intro k
      have := congrArg (fun s : R_115.Series prm => s.coeff (k + 1)) h1
      simp only [LeftSkewPowerSeries.coeff_add, coeff_monomial_mul, LeftSkewPowerSeries.coeff_zero,
        show 1 ≤ k + 1 from by omega, ite_true, Nat.add_sub_cancel, Function.iterate_one,
        one_mul] at this
      have h2 : s2.coeff k = 0 := by
        by_contra h2
        refine hwα ⟨-(s1.coeff k) / s2.coeff k, ?_⟩
        rw [map_div₀, map_neg]
        have h2' : R_115.alpha prm (s2.coeff k) ≠ 0 := by
          rw [map_ne_zero]; exact h2
        rw [div_eq_iff h2']
        linear_combination -this
      refine ⟨?_, h2⟩
      rw [h2, map_zero, mul_zero, add_zero] at this
      exact (R_115.alpha_injective prm) (by rw [this, map_zero])
    intro i
    fin_cases i
    · exact LeftSkewPowerSeries.ext fun k => (hc k).1
    · exact LeftSkewPowerSeries.ext fun k => (hc k).2
  set B := ∑ v ∈ F, ∑ i : Fin 2, (MulOpposite.unop (v i)).snd.bound with hB
  have key : ∀ v ∈ Submodule.span (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ (F : Set (Fin 2 → (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ)),
      (∀ i, (MulOpposite.unop (v i)).fst = 0) ∧
        ∀ i j, B < j → (MulOpposite.unop (v i)).snd.coeff j = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      refine ⟨hindep x (hF ▸ Submodule.subset_span hx), fun i j hj => ?_⟩
      refine coeff_eq_zero_of_bound_lt (lt_of_le_of_lt ?_ hj)
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun v : Fin 2 → (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ => ∑ i : Fin 2, (MulOpposite.unop (v i)).snd.bound)
        (fun _ _ => Nat.zero_le _) hx)
      exact Finset.single_le_sum (f := fun i : Fin 2 => (MulOpposite.unop (x i)).snd.bound)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    | zero => exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
    | add x y _ _ hx hy =>
      refine ⟨fun i => ?_, fun i j hj => ?_⟩
      · simp only [Pi.add_apply, MulOpposite.unop_add, TrivSqZeroExt.fst_add, hx.1 i, hy.1 i,
          add_zero]
      · simp only [Pi.add_apply, MulOpposite.unop_add, TrivSqZeroExt.snd_add,
          SkewInversePoly.coeff_add, hx.2 i j hj, hy.2 i j hj, add_zero]
    | smul c x _ hx =>
      refine ⟨fun i => ?_, fun i j hj => ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.unop_mul, TrivSqZeroExt.fst_mul,
          hx.1 i, zero_mul]
      · simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.unop_mul, TrivSqZeroExt.snd_mul,
          hx.1 i, zero_smul, zero_add, op_smul_def]
        exact coeff_rightAct_eq_zero _ (hx.2 i) hj
  -- the witness of degree `B + 1`
  set vB : Fin 2 → (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm))ᵐᵒᵖ := ![MulOpposite.op (TrivSqZeroExt.inr
      (single (B + 1) (-(⇑(R_115.alpha prm))^[B] w))),
    MulOpposite.op (TrivSqZeroExt.inr (single (B + 1) 1))] with hvB
  have hvBker : vB ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker, hgv]
    refine MulOpposite.unop_injective ?_
    simp only [hvB, Matrix.cons_val_zero, Matrix.cons_val_one, MulOpposite.unop_add,
      MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero, a, b,
      TrivSqZeroExt.inl_mul_inr, smul_def, leftAct_monomial_one_single, mul_one, ← TrivSqZeroExt.inr_add]
    rw [_root_.iterate_map_one, one_mul, ← single_add, neg_add_cancel,
      single_zero_right]
    rfl
  rw [← hF] at hvBker
  have := (key _ hvBker).2 1 (B + 1) (Nat.lt_succ_self B)
  simp [hvB] at this

end DartLean
