module

public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.Rings.R_176.Flag
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `T_ω(ℚ)` is left and right semihereditary (`PROP_000071`)

Both sides are direct "split presentation" arguments built on the IMG lemma
(`R_176.exists_proj_VleM`: every subspace of `Vᵐ` is the image of a flag-preserving
projection), replacing the route through Small's theorem.

* **Left ideals** `L = Σ T xₖ`.  Put `X = (x₁, …, xₘ) : V → Vᵐ`, `f` a flag-preserving projection
  onto `im X`, and `g : Vᵐ → V` with `X g = f`.  For `y = Σ cᵢ xᵢ ∈ L`, `y g = (Σ cᵢ πᵢ) f` is
  flag preserving, so `σ(y) = (y g ιₖ)ₖ ∈ Tᵐ`, and `Σₖ σ(y)ₖ xₖ = y g X = (Σ cᵢ πᵢ) f X = y`.
  So `L` is a direct summand of `Tᵐ`.
* **Right ideals** `I = Σ xₖ T`.  Put `Y = Σ xₖ πₖ : Vᵐ → V`, `f` a flag-preserving projection onto
  `ker Y`, and `h : V → Vᵐ` with `Y h = id` on `im Y`.  For `z = Σ xᵢ cᵢ = Y C ∈ I`,
  `(1 - f) h z = (1 - f) C` is flag preserving, so `σ(z) = (πₖ (1 - f) h z)ₖ ∈ Tᵐ`, and
  `Σₖ xₖ σ(z)ₖ = Y (1 - f) h z = Y h z = z`. -/

namespace R_176

open R_176

theorem single_mem_VleM {m n : ℕ} (k : Fin m) {v : ℕ →₀ ℚ} (hv : v ∈ Vle n) :
    (Pi.single k v : Fin m → ℕ →₀ ℚ) ∈ VleM m n := by
  classical
  refine mem_VleM.mpr fun k' => ?_
  by_cases h : k' = k
  · subst h; rw [Pi.single_eq_same]; exact hv
  · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _

/-- The columns `y g ιₖ` of the section. -/
noncomputable def colMap {m : ℕ} (g : (Fin m → ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ)) (y : R_176) (k : Fin m) :
    Module.End ℚ (ℕ →₀ ℚ) :=
  toEnd y ∘ₗ g ∘ₗ LinearMap.single ℚ (fun _ => ℕ →₀ ℚ) k

/-- **Split presentation of a left ideal.** -/
theorem projective_of_colMap (L : Ideal R_176) {m : ℕ} (x : Fin m → R_176)
    (hxL : ∀ c : Fin m → R_176, ∑ i, c i • x i ∈ L)
    (g : (Fin m → ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ))
    (hmem : ∀ y ∈ L, ∀ k, colMap g y k ∈ R_176Sub)
    (hid : ∀ y ∈ L, ∀ v, ∑ k, toEnd y (g (Pi.single k (toEnd (x k) v))) = toEnd y v) :
    Module.Projective R_176 L := by
  let σ : L →ₗ[R_176] (Fin m → R_176) :=
    { toFun := fun y k => ⟨colMap g y.val k, hmem y.val y.property k⟩
      map_add' := fun a b => by
        funext k
        apply Subtype.ext
        change colMap g (a.val + b.val) k = colMap g a.val k + colMap g b.val k
        simp only [colMap, map_add, LinearMap.add_comp]
      map_smul' := fun r y => by
        funext k
        apply Subtype.ext
        change colMap g (r * y.val) k = toEnd r * colMap g y.val k
        simp only [colMap, map_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc] }
  have hσ : ∀ (y : L) (k : Fin m), toEnd (σ y k) = colMap g y.val k := fun _ _ => rfl
  let π : (Fin m → R_176) →ₗ[R_176] L :=
    LinearMap.codRestrict L (Fintype.linearCombination R_176 x)
      (fun c => by rw [Fintype.linearCombination_apply]; exact hxL c)
  refine Module.Projective.of_split σ π (LinearMap.ext fun y => Subtype.ext ?_)
  change Fintype.linearCombination R_176 x (σ y) = y.val
  rw [Fintype.linearCombination_apply]
  apply toEnd_injective
  refine LinearMap.ext fun v => ?_
  rw [map_sum, LinearMap.sum_apply, ← hid y.val y.property v]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, map_mul, mul_apply_eq_comp, hσ]
  rfl

/-- **Split presentation of a right ideal** (a left ideal of `Tᵐᵒᵖ`), given row maps `P k`. -/
theorem projective_of_rowMaps (I : Ideal R_176ᵐᵒᵖ) {m : ℕ} (x : Fin m → R_176)
    (hxI : ∀ c : Fin m → R_176ᵐᵒᵖ, ∑ i, c i • MulOpposite.op (x i) ∈ I)
    (P : Fin m → Module.End ℚ (ℕ →₀ ℚ))
    (hmem : ∀ z ∈ I, ∀ k, P k * toEnd z.unop ∈ R_176Sub)
    (hid : ∀ z ∈ I, ∑ k, toEnd (x k) * (P k * toEnd z.unop) = toEnd z.unop) :
    Module.Projective R_176ᵐᵒᵖ I := by
  let σ : I →ₗ[R_176ᵐᵒᵖ] (Fin m → R_176ᵐᵒᵖ) :=
    { toFun := fun z k => MulOpposite.op ⟨P k * toEnd z.val.unop, hmem z.val z.property k⟩
      map_add' := fun a b => by
        funext k
        apply MulOpposite.unop_injective
        apply Subtype.ext
        change P k * toEnd (a.val.unop + b.val.unop) = P k * toEnd a.val.unop + P k * toEnd b.val.unop
        rw [map_add, mul_add]
      map_smul' := fun r z => by
        funext k
        apply MulOpposite.unop_injective
        apply Subtype.ext
        change P k * toEnd (z.val.unop * r.unop) = P k * toEnd z.val.unop * toEnd r.unop
        rw [map_mul, mul_assoc] }
  have hσ : ∀ (z : I) (k : Fin m), toEnd (σ z k).unop = P k * toEnd z.val.unop := fun _ _ => rfl
  let π : (Fin m → R_176ᵐᵒᵖ) →ₗ[R_176ᵐᵒᵖ] I :=
    LinearMap.codRestrict I (Fintype.linearCombination R_176ᵐᵒᵖ (fun i => MulOpposite.op (x i)))
      (fun c => by rw [Fintype.linearCombination_apply]; exact hxI c)
  refine Module.Projective.of_split σ π (LinearMap.ext fun z => Subtype.ext ?_)
  change Fintype.linearCombination R_176ᵐᵒᵖ (fun i => MulOpposite.op (x i)) (σ z) = z.val
  rw [Fintype.linearCombination_apply]
  apply MulOpposite.unop_injective
  apply toEnd_injective
  rw [Finset.unop_sum, map_sum, ← hid z.val z.property]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, MulOpposite.unop_mul, map_mul, hσ, MulOpposite.unop_op]

end R_176

open R_176 R_176 in
/-- **`T_ω(ℚ)` is left semihereditary.** -/
@[dart_ring_property]
theorem P_71_left_R_176 : P_71.left R_176 := by
  classical
  intro L hL
  obtain ⟨m, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hL
  obtain ⟨X, hXapp⟩ : ∃ X : (ℕ →₀ ℚ) →ₗ[ℚ] (Fin m → ℕ →₀ ℚ), ∀ v k, X v k = toEnd (x k) v :=
    ⟨LinearMap.pi fun k => toEnd (x k), fun _ _ => rfl⟩
  obtain ⟨f, hfW, hffix, hfflag⟩ := exists_proj_VleM (LinearMap.range X)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective X.rangeRestrict
    (LinearMap.range_rangeRestrict X)
  obtain ⟨g, hXg⟩ : ∃ g : (Fin m → ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ), ∀ u, X (g u) = f u :=
    ⟨s ∘ₗ LinearMap.codRestrict _ f hfW, fun u =>
      congrArg Subtype.val (LinearMap.congr_fun hs (LinearMap.codRestrict _ f hfW u))⟩
  have hexp : ∀ y ∈ L, ∃ c : Fin m → R_176, toEnd y = ∑ i, toEnd (c i) * toEnd (x i) := by
    intro y hy
    rw [← hx] at hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R_176).mp hy
    exact ⟨c, by simp only [map_sum, smul_eq_mul, map_mul]⟩
  have key : ∀ y ∈ L, ∃ c : Fin m → R_176,
      toEnd y = ∑ i, toEnd (c i) * toEnd (x i) ∧
      ∀ u, toEnd y (g u) = ∑ i, toEnd (c i) ((f u) i) := by
    intro y hy
    obtain ⟨c, hc⟩ := hexp y hy
    refine ⟨c, hc, fun u => ?_⟩
    rw [hc, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp, ← hXapp, hXg]
  refine projective_of_colMap L x (fun c => ?_) g (fun y hy k => ?_) (fun y hy v => ?_)
  · rw [← hx]
    exact (Submodule.mem_span_range_iff_exists_fun R_176).mpr ⟨c, rfl⟩
  · obtain ⟨c, -, hc⟩ := key y hy
    refine mem_R_176Sub_iff.mpr fun n v hv => ?_
    simp only [colMap, LinearMap.comp_apply, LinearMap.coe_single]
    rw [hc]
    exact Submodule.sum_mem _ fun i _ =>
      toEnd_preserves (c i) (mem_VleM.mp (hfflag n _ (single_mem_VleM k hv)) i)
  · obtain ⟨c, hc1, hc⟩ := key y hy
    rw [← map_sum, ← map_sum, Finset.univ_sum_single, hc]
    have hXv : X v = fun k => toEnd (x k) v := funext (hXapp v)
    have hfX : f (fun k => toEnd (x k) v) = fun k => toEnd (x k) v := hXv ▸ hffix _ ⟨v, rfl⟩
    rw [hfX, hc1, LinearMap.sum_apply]
    rfl

open R_176 R_176 in
/-- **`T_ω(ℚ)` is right semihereditary.** -/
@[dart_ring_property]
theorem P_71_right_R_176 : P_71.right R_176 := by
  classical
  intro I hI
  obtain ⟨m, x', hx'⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  set x : Fin m → R_176 := fun i => (x' i).unop
  have hx : Submodule.span R_176ᵐᵒᵖ (Set.range fun i => MulOpposite.op (x i)) = I := hx'
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin m → ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ), ∀ u, Y u = ∑ k, toEnd (x k) (u k) :=
    ⟨∑ k, toEnd (x k) ∘ₗ LinearMap.proj k, fun u => by simp⟩
  obtain ⟨f, hfW, hffix, hfflag⟩ := exists_proj_VleM (LinearMap.ker Y)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective Y.rangeRestrict
    (LinearMap.range_rangeRestrict Y)
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range Y).subtype
    (Submodule.ker_subtype _)
  obtain ⟨h, hh⟩ : ∃ h : (ℕ →₀ ℚ) →ₗ[ℚ] (Fin m → ℕ →₀ ℚ), ∀ v ∈ LinearMap.range Y, Y (h v) = v := by
    refine ⟨s ∘ₗ q, fun v hv => ?_⟩
    have h1 : q v = ⟨v, hv⟩ := LinearMap.congr_fun hq ⟨v, hv⟩
    have h2 : ((Y.rangeRestrict (s ⟨v, hv⟩) : LinearMap.range Y) : ℕ →₀ ℚ) = v :=
      congrArg Subtype.val (LinearMap.congr_fun hs ⟨v, hv⟩)
    change Y (s (q v)) = v
    rw [h1]
    exact h2
  have hYf : ∀ u, Y (f u) = 0 := fun u => hfW u
  have hexp : ∀ z ∈ I, ∃ c : Fin m → R_176, ∀ v, toEnd z.unop v = Y (fun i => toEnd (c i) v) := by
    intro z hz
    rw [← hx] at hz
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R_176ᵐᵒᵖ).mp hz
    refine ⟨fun i => (c i).unop, fun v => ?_⟩
    rw [hY, Finset.unop_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op, map_mul, mul_apply_eq_comp]
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin m → ℕ →₀ ℚ) →ₗ[ℚ] (Fin m → ℕ →₀ ℚ), ∀ u, Q u = u - f u :=
    ⟨LinearMap.id - f, fun _ => rfl⟩
  let P : Fin m → Module.End ℚ (ℕ →₀ ℚ) := fun k => LinearMap.proj k ∘ₗ Q ∘ₗ h
  have hP : ∀ k v, P k v = Q (h v) k := fun _ _ => rfl
  -- `(1 - f) h (Y C) = (1 - f) C`
  have hkey : ∀ u : Fin m → ℕ →₀ ℚ, Q (h (Y u)) = Q u := by
    intro u
    have hk : h (Y u) - u ∈ LinearMap.ker Y := by
      rw [LinearMap.mem_ker, map_sub, hh _ ⟨u, rfl⟩, sub_self]
    have := hffix _ hk
    rw [← sub_eq_zero, ← map_sub, hQ, this, sub_self]
  refine projective_of_rowMaps I x (fun c => ?_) P (fun z hz k => ?_) (fun z hz => ?_)
  · rw [← hx]
    exact (Submodule.mem_span_range_iff_exists_fun R_176ᵐᵒᵖ).mpr ⟨c, rfl⟩
  · obtain ⟨c, hc⟩ := hexp z hz
    refine mem_R_176Sub_iff.mpr fun n v hv => ?_
    have hC : (fun i => toEnd (c i) v) ∈ VleM m n :=
      mem_VleM.mpr fun i => toEnd_preserves (c i) hv
    rw [mul_apply_eq_comp, hc, hP, hkey, hQ, Pi.sub_apply]
    exact Submodule.sub_mem _ (mem_VleM.mp hC k) (mem_VleM.mp (hfflag n _ hC) k)
  · obtain ⟨c, hc⟩ := hexp z hz
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply]
    simp only [mul_apply_eq_comp, hP]
    rw [← hY, hQ, map_sub, hYf, sub_zero]
    exact hh _ ⟨_, (hc v).symm⟩

end DartLean
