module

public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Rings.R_142.Structure

@[expose] public section

namespace DartLean

open IdealHomExtension

/-! # `RING_000142` is **neither left nor right simple-injective**

DART leaves this cell blank.

Both witnesses are "infinite sums of right (resp. left) multiplications": a left ideal
`T = Σ R gᵢ`, and `f(t) = Σⱼ t uⱼ`, which is a finite sum on `T` because `gᵢ uⱼ = 0` for `j ≫ i`
(`R_142`).  Its range is the minimal left ideal `R ε₀`, and an extension `t ↦ t c` would make a
matrix-coefficient pattern of `c` impossible for an element of `R_93 ⊗ R_93`:
* **left**: `gᵢ = E₀ᵢ ⊗ E₀₀`, `uⱼ = Eⱼ₀ ⊗ E₀₀`, forcing `c_{(i,0),(0,0)} = 1` for all `i`;
* **right** (in `R_142ᵐᵒᵖ`): `g_{(i,j)} = Eᵢ₀ ⊗ Eⱼ₀`, `uₖ = E₀ₖ ⊗ E₀ₖ`, forcing the
  coefficients `c_{(0,0),(i,j)} = δᵢⱼ`, an infinite-rank identity matrix. -/

namespace R_142

variable {A : Type*} [Ring A] {ι : Type*} (g : ι → A) (u : ℕ → A)

theorem eventually_zero (hgu : ∀ i, ∃ N, ∀ j ≥ N, g i * u j = 0) :
    ∀ t ∈ Submodule.span A (Set.range g), ∃ N, ∀ j ≥ N, t * u j = 0 := by
  intro t ht
  induction ht using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hgu i
  | zero => exact ⟨0, fun j _ => zero_mul _⟩
  | add x y _ _ hx hy =>
      obtain ⟨N₁, h₁⟩ := hx
      obtain ⟨N₂, h₂⟩ := hy
      exact ⟨max N₁ N₂, fun j hj => by
        rw [add_mul, h₁ j (le_of_max_le_left hj), h₂ j (le_of_max_le_right hj), add_zero]⟩
  | smul r x _ hx =>
      obtain ⟨N, h⟩ := hx
      exact ⟨N, fun j hj => by rw [smul_eq_mul, mul_assoc, h j hj, mul_zero]⟩

theorem sum_stable {t : A} {N : ℕ} (hN : ∀ j ≥ N, t * u j = 0) {M : ℕ} (hM : N ≤ M) :
    ∑ j ∈ Finset.range M, t * u j = ∑ j ∈ Finset.range N, t * u j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [← add_assoc, Finset.sum_range_succ, ih (Nat.le_add_right _ _),
        hN _ (Nat.le_add_right _ _), add_zero]

variable (hgu : ∀ i, ∃ N, ∀ j ≥ N, g i * u j = 0)

/-- `f(t) = Σⱼ t uⱼ` on `T = Σ R gᵢ`. -/
noncomputable def f : Submodule.span A (Set.range g) →ₗ[A] A where
  toFun t := ∑ j ∈ Finset.range (eventually_zero g u hgu t.val t.property).choose, t.val * u j
  map_add' x y := by
    have hx := (eventually_zero g u hgu x.val x.property).choose_spec
    have hy := (eventually_zero g u hgu y.val y.property).choose_spec
    have hxy := (eventually_zero g u hgu (x + y).val (x + y).property).choose_spec
    set Nx := (eventually_zero g u hgu x.val x.property).choose
    set Ny := (eventually_zero g u hgu y.val y.property).choose
    set Nxy := (eventually_zero g u hgu (x + y).val (x + y).property).choose
    set M := max Nxy (max Nx Ny)
    rw [← sum_stable u hxy (le_max_left Nxy (max Nx Ny)),
      ← sum_stable u hx (le_trans (le_max_left Nx Ny) (le_max_right _ _)),
      ← sum_stable u hy (le_trans (le_max_right Nx Ny) (le_max_right _ _)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => add_mul _ _ _
  map_smul' r x := by
    have hx := (eventually_zero g u hgu x.val x.property).choose_spec
    have hrx := (eventually_zero g u hgu (r • x).val (r • x).property).choose_spec
    set Nx := (eventually_zero g u hgu x.val x.property).choose
    set Nrx := (eventually_zero g u hgu (r • x).val (r • x).property).choose
    rw [← sum_stable u hrx (le_max_left Nrx Nx), ← sum_stable u hx (le_max_right Nrx Nx),
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Submodule.coe_smul, smul_eq_mul, mul_assoc]

theorem f_apply (t : Submodule.span A (Set.range g)) {N : ℕ} (hN : ∀ j ≥ N, t.val * u j = 0) :
    f g u hgu t = ∑ j ∈ Finset.range N, t.val * u j := by
  have h0 := (eventually_zero g u hgu t.val t.property).choose_spec
  change ∑ j ∈ Finset.range (eventually_zero g u hgu t.val t.property).choose, t.val * u j = _
  rw [← sum_stable u h0 (le_max_left _ N), ← sum_stable u hN (le_max_right _ N)]

/-- **The generic refutation.**  If the `uⱼ` land in `R e` (`uⱼ e = uⱼ`), `R e` is simple, the
values `f(gᵢ) = wᵢ` are as stated with `e` among them, and no single `c` has `gᵢ c = wᵢ` for all
`i`, then `R` is not (left) simple-injective. -/
theorem not_P_107 (e : A) (hue : ∀ j, u j * e = u j)
    (hsimple : IsSimpleModule A (Submodule.span A {e})) (w : ι → A)
    (hw : ∀ i, ∃ N, (∀ j ≥ N, g i * u j = 0) ∧ ∑ j ∈ Finset.range N, g i * u j = w i)
    (i₀ : ι) (hi₀ : w i₀ = e) (hno : ∀ c : A, ∃ i, g i * c ≠ w i) : ¬ P_107.left A := by
  intro h
  have hgu : ∀ i, ∃ N, ∀ j ≥ N, g i * u j = 0 := fun i =>
    let ⟨N, hN, _⟩ := hw i; ⟨N, hN⟩
  have hfg : ∀ i, f g u hgu ⟨g i, Submodule.subset_span ⟨i, rfl⟩⟩ = w i := by
    intro i
    obtain ⟨N, hN, hs⟩ := hw i
    rw [f_apply g u hgu _ hN, hs]
  have hrange : LinearMap.range (f g u hgu) = Submodule.span A {e} := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      obtain ⟨N, hN⟩ := eventually_zero g u hgu t.val t.property
      rw [f_apply g u hgu t hN]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← hue j, ← mul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨_, (hfg i₀).trans hi₀⟩
  obtain ⟨G, hG⟩ := h _ (f g u hgu) (hrange ▸ hsimple)
  obtain ⟨i, hi⟩ := hno (G 1)
  apply hi
  have := hG (g i) (Submodule.subset_span ⟨i, rfl⟩)
  rw [hfg i, ← mul_one (g i), ← smul_eq_mul, map_smul, smul_eq_mul] at this
  exact this

end R_142

/-- A finite-rank "identity matrix" is impossible: `Σₘ αᵢₘ βⱼₘ = δᵢⱼ` for all `i, j : ℕ` cannot
hold with `m` ranging over a finite type. -/
theorem R_142.not_finite_identity {κ : Type*} [Fintype κ] (α β : ℕ → κ → ℚ)
    (h : ∀ i j, ∑ m, α i m * β j m = if i = j then 1 else 0) : False := by
  set v : Fin (Fintype.card κ + 1) → (κ → ℚ) := fun i => α i
  have hv : ¬ LinearIndependent ℚ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hv
  apply hi₀
  have key : ∑ i, c i * (∑ m, α i m * β i₀ m) = 0 := by
    have hm : ∀ m, ∑ i, c i * α i m = 0 := fun m => by
      simpa [v] using congrFun hc m
    calc ∑ i, c i * (∑ m, α i m * β i₀ m) = ∑ m, (∑ i, c i * α i m) * β i₀ m := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [hm]
  rw [← key]
  simp only [h, Fin.val_inj]
  simp

namespace R_142

open R_93

/-- `gᵢ = E₀ᵢ ⊗ E₀₀`. -/
noncomputable def gL (i : ℕ) : R_142 := tp (mUnit 0 i) (coordElt 0)
/-- `uⱼ = Eⱼ₀ ⊗ E₀₀`. -/
noncomputable def uL (j : ℕ) : R_142 := tp (mUnit j 0) (coordElt 0)

theorem gL_mul_uL (i j : ℕ) : gL i * uL j = if i = j then Pelt 0 0 else 0 := by
  rw [gL, uL, tp_mul_tp, mUnit_mul_mUnit, coordElt_mul_coordElt_self, tp_smul_left, Pelt_eq_tp,
    coordElt_eq_mUnit 0]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem isSimpleModule_span_Pelt : IsSimpleModule R_142 (Submodule.span R_142 {Pelt 0 0}) := by
  refine isSimpleModule_of_forall_span _ ?_ ?_
  · intro hc
    have := Submodule.mem_span_singleton_self (R := R_142) (Pelt 0 0)
    rw [hc, Submodule.mem_bot] at this
    exact Pelt_ne_zero 0 0 this
  · intro x hx hx0
    refine le_antisymm (by rwa [Submodule.span_le, Set.singleton_subset_iff]) ?_
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hx' : (r • Pelt 0 0) * Pelt 0 0 ≠ 0 := by
      rwa [smul_eq_mul, mul_assoc, Pelt_mul_Pelt]
    obtain ⟨d, hd⟩ := exists_mul_mul_Pelt_zero_eq hx'
    have e : d * (r • Pelt 0 0) = Pelt 0 0 := by
      calc d * (r • Pelt 0 0) = d * (r • Pelt 0 0) * Pelt 0 0 := by
            rw [smul_eq_mul, mul_assoc d, mul_assoc r, Pelt_mul_Pelt]
        _ = Pelt 0 0 := hd
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have := Submodule.smul_mem (Submodule.span R_142 {r • Pelt 0 0}) d
      (Submodule.mem_span_singleton_self _)
    rw [show d • (r • Pelt 0 0) = Pelt 0 0 from e] at this
    exact this

end R_142

/-- **`PROP_000107` (simple-injective) fails on the left for `RING_000142`**, refuting DART. -/
@[dart_ring_property]
theorem not_P_107_left_R_142 : ¬ P_107.left R_142 := by
  refine R_142.not_P_107 R_142.gL R_142.uL (R_142.Pelt 0 0) (fun j => ?_)
    R_142.isSimpleModule_span_Pelt (fun _ => R_142.Pelt 0 0) (fun i => ⟨i + 1, fun j hj => ?_, ?_⟩)
    0 rfl (fun c => ?_)
  · rw [R_142.uL, R_142.Pelt_eq_tp, R_142.tp_mul_tp, R_93.coordElt_eq_mUnit,
      R_93.mUnit_mul_mUnit, R_93.mUnit_mul_mUnit]
    simp
  · simp [R_142.gL_mul_uL, show i ≠ j by omega]
  · rw [Finset.sum_eq_single i]
    · simp [R_142.gL_mul_uL]
    · intro j _ hj; simp [R_142.gL_mul_uL, Ne.symm hj]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) h
  · obtain ⟨N, hN⟩ : ∃ N, ∀ i ≥ N, R_142.coef2 i 0 0 0 c = 0 := by
      induction c using TensorProduct.inductionOn with
      | tmul a b =>
          obtain ⟨N, hN⟩ := R_93.exists_coef_eq_zero 0 a
          exact ⟨N, fun i hi => by rw [R_142.coef2_tmul, hN i hi, zero_mul]⟩
      | add x y hx hy =>
          obtain ⟨N₁, h₁⟩ := hx
          obtain ⟨N₂, h₂⟩ := hy
          exact ⟨max N₁ N₂, fun i hi => by
            rw [R_142.coef2_add, h₁ i (le_of_max_le_left hi), h₂ i (le_of_max_le_right hi),
              add_zero]⟩
    refine ⟨N, fun hc => ?_⟩
    have key : ∀ z : R_142, R_142.coef2 0 0 0 0 (R_142.gL N * z) = R_142.coef2 N 0 0 0 z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
          rw [R_142.gL, R_142.tp_def, Algebra.TensorProduct.tmul_mul_tmul, R_142.coef2_tmul,
            R_142.coef2_tmul, R_93.coef_mUnit_mul, R_93.coef_coordElt_mul]
      | add x y hx hy => rw [mul_add, R_142.coef2_add, R_142.coef2_add, hx, hy]
    have h1 := key c
    rw [hc, hN N le_rfl, R_142.Pelt, R_142.coef2_tmul, R_93.coordElt_eq_mUnit] at h1
    rw [R_93.mUnit, R_93.coef_apply] at h1
    simp at h1

namespace R_142

open R_93 MulOpposite

/-- `t_{(i,j)} = Eᵢ₀ ⊗ Eⱼ₀`. -/
noncomputable def tR (p : ℕ × ℕ) : R_142 := tp (mUnit p.1 0) (mUnit p.2 0)
/-- `vₖ = E₀ₖ ⊗ E₀ₖ`. -/
noncomputable def vR (k : ℕ) : R_142 := tp (mUnit 0 k) (mUnit 0 k)

theorem vR_mul_tR (k : ℕ) (p : ℕ × ℕ) :
    vR k * tR p = if k = p.1 ∧ k = p.2 then Pelt 0 0 else 0 := by
  rw [vR, tR, tp_mul_tp, mUnit_mul_mUnit, mUnit_mul_mUnit, tp_smul_left, tp_smul_right,
    Pelt_eq_tp, coordElt_eq_mUnit 0, smul_smul]
  by_cases h1 : k = p.1 <;> by_cases h2 : k = p.2
  · subst h1; rw [h2]; simp
  · have h3 : p.1 ≠ p.2 := h1 ▸ h2
    simp [h1, h3]
  · simp [h1, Finsupp.single_apply]
  · simp [h1, Finsupp.single_apply]

theorem coef2_Pelt_zero : coef2 0 0 0 0 (Pelt 0 0) = 1 := by
  rw [Pelt, coef2_tmul, coef_apply, toEnd_coordElt_apply]
  simp

theorem isSimpleModule_span_op_Pelt :
    IsSimpleModule R_142ᵐᵒᵖ (Submodule.span R_142ᵐᵒᵖ {op (Pelt 0 0)}) := by
  refine isSimpleModule_of_forall_span _ ?_ ?_
  · intro hc
    have := Submodule.mem_span_singleton_self (R := R_142ᵐᵒᵖ) (op (Pelt 0 0))
    rw [hc, Submodule.mem_bot] at this
    exact Pelt_ne_zero 0 0 (op_injective this)
  · intro x hx hx0
    refine le_antisymm (by rwa [Submodule.span_le, Set.singleton_subset_iff]) ?_
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hmem : (r • op (Pelt 0 0)).unop ∈ rIdeal (Pelt 0 0) :=
      mem_rIdeal.mpr ⟨r.unop, rfl⟩
    have hne : (r • op (Pelt 0 0)).unop ≠ 0 := fun h => hx0 (unop_injective h)
    obtain ⟨b, hb⟩ := exists_mul_eq_Pelt hmem hne
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have := Submodule.smul_mem (Submodule.span R_142ᵐᵒᵖ {r • op (Pelt 0 0)}) (op b)
      (Submodule.mem_span_singleton_self _)
    rw [show op b • (r • op (Pelt 0 0)) = op (Pelt 0 0) from unop_injective hb] at this
    exact this

end R_142

/-- **`PROP_000107` (simple-injective) fails on the right for `RING_000142`**, refuting DART. -/
@[dart_ring_property]
theorem not_P_107_right_R_142 : ¬ P_107.right R_142 := by
  classical
  refine R_142.not_P_107 (fun p => MulOpposite.op (R_142.tR p))
    (fun k => MulOpposite.op (R_142.vR k)) (MulOpposite.op (R_142.Pelt 0 0)) (fun k => ?_)
    R_142.isSimpleModule_span_op_Pelt
    (fun p => if p.1 = p.2 then MulOpposite.op (R_142.Pelt 0 0) else 0)
    (fun p => ⟨max p.1 p.2 + 1, fun k hk => ?_, ?_⟩) (0, 0) (by simp) (fun c => ?_)
  · refine MulOpposite.unop_injective ?_
    change R_142.Pelt 0 0 * R_142.vR k = R_142.vR k
    rw [R_142.vR, R_142.Pelt_eq_tp, R_142.tp_mul_tp, R_93.coordElt_eq_mUnit,
      R_93.mUnit_mul_mUnit]
    simp
  · refine MulOpposite.unop_injective ?_
    change R_142.vR k * R_142.tR p = 0
    rw [R_142.vR_mul_tR]
    exact ite_eq_right_iff.mpr fun h => absurd h.1 (by omega)
  · change ∑ k ∈ Finset.range _, MulOpposite.op (R_142.vR k * R_142.tR p) = _
    simp_rw [R_142.vR_mul_tR]
    rw [Finset.sum_eq_single p.1]
    · by_cases h : p.1 = p.2 <;> simp [h]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · by_contra hall
    push Not at hall
    have hcoef : ∀ i j, R_142.coef2 0 0 i j c.unop = if i = j then 1 else 0 := by
      intro i j
      have h1 := congrArg (fun z : R_142ᵐᵒᵖ => R_142.coef2 0 0 0 0 z.unop) (hall (i, j))
      have key : ∀ z : R_142, R_142.coef2 0 0 0 0 (z * R_142.tR (i, j)) = R_142.coef2 0 0 i j z := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul a b =>
            rw [R_142.tR, R_142.tp_def, Algebra.TensorProduct.tmul_mul_tmul, R_142.coef2_tmul,
              R_142.coef2_tmul, R_93.coef_mul_mUnit, R_93.coef_mul_mUnit]
        | add x y hx hy => rw [add_mul, R_142.coef2_add, R_142.coef2_add, hx, hy]
      change R_142.coef2 0 0 0 0 (c.unop * R_142.tR (i, j)) = _ at h1
      rw [key] at h1
      rw [h1]
      by_cases h : i = j <;> simp [h, R_142.coef2_Pelt_zero]
    obtain ⟨S, hS⟩ := TensorProduct.exists_finset (R := ℚ) (c.unop : TensorProduct ℚ R_93 R_93)
    refine R_142.not_finite_identity (κ := S) (fun i s => R_93.coef 0 i s.val.1)
      (fun j s => R_93.coef 0 j s.val.2) fun i j => ?_
    rw [← hcoef i j]
    rw [hS, map_sum, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun s _ => (R_142.coef2_tmul 0 0 i j s.val.1 s.val.2).symm

end DartLean
