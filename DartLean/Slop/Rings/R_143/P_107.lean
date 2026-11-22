module

public import DartLean.Slop.Rings.R_142.P_107
public import DartLean.Slop.Rings.R_143.Properties

@[expose] public section

namespace DartLean

variable (prm : R_143.Param)

open IdealHomExtension MulOpposite

/-! # `RING_000143` is not simple-injective on either side (`PROP_000107`)

* **Left.**  Kaplansky's left witness for `R_142` (`not_P_107_left_R_142`: `T = Σ R gᵢ`,
  `f(t) = Σⱼ t uⱼ` with simple range `R ε₀`) is transplanted into the corner
  `a ↦ [[a, 0], [0, 0]]` of `R_143`; an extension `t ↦ t c` would give `gᵢ c₁₁ = ε₀` for all `i`
  in `R_142`, impossible by the same matrix-coefficient count.
* **Right.**  `T = n₀ R` with `n₀ = [[0, 1̄], [0, 0]]` (so `T = {[[0, s·1̄], [0, 0]]}`) and
  `F(x) = [[0, 0], [0, ψ(x₁₂)]]` for a `ℚ`-functional `ψ` with `ψ(1̄) = 1`: right linear, with
  simple image `F R = ℚ F`.  An extension is `x ↦ c x`, but `c n₀` has zero diagonal while
  `F(n₀) = [[0, 0], [0, 1]]`. -/

namespace R_143

/-- The corner embedding `a ↦ [[a, 0], [0, 0]]` (multiplicative, not unital). -/
noncomputable def dg (a : R_142) : R_143 prm := R_143.diag prm (a, 0)

theorem dg_mul (a b : R_142) : dg prm a * dg prm b = dg prm (a * b) := by
  rw [dg, dg, dg, ← map_mul, Prod.mk_mul_mk, mul_zero]

theorem dg_zero : dg prm 0 = 0 := by
  rw [dg, show ((0 : R_142), (0 : ℚ)) = 0 from rfl, map_zero]

theorem fst_dg (a : R_142) : (dg prm a).fst = (a, 0) := rfl

theorem snd_dg (a : R_142) : (dg prm a).snd = 0 := rfl

theorem dg_injective : Function.Injective (dg prm) := fun a b h => by
  have := congrArg (fun t : R_143 prm => t.fst.1) h
  exact this

/-- The coefficient obstruction of `not_P_107_left_R_142`: no `c` has `gᵢ c = ε₀` for all `i`. -/
theorem exists_gL_mul_ne (c : R_142) : ∃ i, R_142.gL i * c ≠ R_142.Pelt 0 0 := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ i ≥ N, R_142.coef2 i 0 0 0 c = 0 := by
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

theorem isSimpleModule_span_dg_Pelt :
    IsSimpleModule (R_143 prm) (Submodule.span (R_143 prm) {dg prm (R_142.Pelt 0 0)}) := by
  refine isSimpleModule_of_forall_span _ ?_ ?_
  · intro hc
    have := Submodule.mem_span_singleton_self (R := R_143 prm) (dg prm (R_142.Pelt 0 0))
    rw [hc, Submodule.mem_bot] at this
    exact R_142.Pelt_ne_zero 0 0 (dg_injective prm (this.trans (dg_zero prm).symm))
  · intro x hx hx0
    refine le_antisymm (by rwa [Submodule.span_le, Set.singleton_subset_iff]) ?_
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    -- `r • E = [[r₁₁ ε₀, 0], [0, 0]]`
    have hrE : r • dg prm (R_142.Pelt 0 0) = dg prm (r.fst.1 * R_142.Pelt 0 0) := by
      refine TrivSqZeroExt.ext ?_ ?_
      · change (r * dg prm _).fst = _
        rw [R_143.fst_mul prm, fst_dg prm, fst_dg prm]
        exact Prod.ext rfl (mul_zero _)
      · change (r * dg prm _).snd = _
        rw [R_143.snd_mul prm, snd_dg prm, smul_zero, snd_dg prm, fst_dg prm]
        rw [R_143.op_smul_def prm]
        change (0 : R_143N prm) + (0 : ℚ) • r.snd = 0
        rw [zero_smul, add_zero]
    rw [hrE] at hx0 ⊢
    have hne : r.fst.1 * R_142.Pelt 0 0 * R_142.Pelt 0 0 ≠ 0 := by
      rw [mul_assoc, R_142.Pelt_mul_Pelt]
      exact fun h => hx0 (by rw [h, dg_zero prm])
    obtain ⟨d, hd⟩ := R_142.exists_mul_mul_Pelt_zero_eq hne
    have hrP : r.fst.1 * R_142.Pelt 0 0 * R_142.Pelt 0 0 = r.fst.1 * R_142.Pelt 0 0 := by
      rw [mul_assoc, R_142.Pelt_mul_Pelt]
    have e : d * (r.fst.1 * R_142.Pelt 0 0) = R_142.Pelt 0 0 := by
      calc d * (r.fst.1 * R_142.Pelt 0 0)
          = d * (r.fst.1 * R_142.Pelt 0 0 * R_142.Pelt 0 0) := by rw [hrP]
        _ = R_142.Pelt 0 0 := by rw [← mul_assoc, hd]
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have := Submodule.smul_mem (Submodule.span (R_143 prm) {dg prm (r.fst.1 * R_142.Pelt 0 0)})
        (dg prm d)
      (Submodule.mem_span_singleton_self _)
    rwa [smul_eq_mul, dg_mul prm, e] at this

end R_143

/-- **`PROP_000107` (simple-injective) fails on the left for `RING_000143`.** -/
@[dart_ring_property]
theorem not_P_107_left_R_143 : ¬ P_107.left (R_143 prm) := by
  classical
  refine R_142.not_P_107 (fun i => R_143.dg prm (R_142.gL i)) (fun j => R_143.dg prm (R_142.uL j))
    (R_143.dg prm (R_142.Pelt 0 0)) (fun j => ?_) (R_143.isSimpleModule_span_dg_Pelt prm)
    (fun _ => R_143.dg prm (R_142.Pelt 0 0)) (fun i => ⟨i + 1, fun j hj => ?_, ?_⟩) 0 rfl
    (fun c => ?_)
  · rw [R_143.dg_mul prm]
    congr 1
    rw [R_142.uL, R_142.Pelt_eq_tp, R_142.tp_mul_tp, R_93.coordElt_eq_mUnit,
      R_93.mUnit_mul_mUnit, R_93.mUnit_mul_mUnit]
    simp
  · simp [R_143.dg_mul prm, R_142.gL_mul_uL, show i ≠ j by omega, R_143.dg_zero prm]
  · rw [Finset.sum_eq_single i]
    · simp [R_143.dg_mul prm, R_142.gL_mul_uL]
    · intro j _ hj
      simp [R_143.dg_mul prm, R_142.gL_mul_uL, Ne.symm hj, R_143.dg_zero prm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) h
  · obtain ⟨i, hi⟩ := R_143.exists_gL_mul_ne c.fst.1
    refine ⟨i, fun h => hi ?_⟩
    have := congrArg (fun t : R_143 prm => t.fst.1) h
    simp only [R_143.fst_mul prm] at this
    exact this

/-- **`PROP_000107` (simple-injective) fails on the right for `RING_000143`.** -/
@[dart_ring_property]
theorem not_P_107_right_R_143 : ¬ P_107.right (R_143 prm) := by
  intro h
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℚ (R_143.R_143N_mk_one_ne_zero prm)
  set n₀ : R_143 prm := R_143.offDiag prm (R_143.oneBar prm) with hn₀
  set T : Ideal (R_143 prm)ᵐᵒᵖ := Ideal.span {op n₀} with hT
  have hTfst : ∀ y ∈ T, y.unop.fst = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        rw [Set.mem_singleton_iff] at hz
        rw [hz]; rfl
    | zero => rfl
    | add y z _ _ hy hz =>
        change y.unop.fst + z.unop.fst = 0
        rw [hy, hz, add_zero]
    | smul r y _ hy =>
        change (y.unop * r.unop).fst = 0
        rw [R_143.fst_mul prm, hy, zero_mul]
  -- `diag (0, s)` and its arithmetic
  let dq : ℚ → R_143 prm := fun s => R_143.diag prm (0, s)
  have dq_mul : ∀ (s : ℚ) (r : R_143 prm), dq s * r = dq (s * r.fst.2) := by
    intro s r
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [R_143.fst_mul prm]
      exact Prod.ext (zero_mul _) rfl
    · rw [R_143.snd_mul prm]
      change (0 : R_142) • r.snd + r.fst.2 • (0 : R_143N prm) = 0
      rw [zero_smul, smul_zero, add_zero]
  let F : T →ₗ[(R_143 prm)ᵐᵒᵖ] (R_143 prm)ᵐᵒᵖ :=
    { toFun := fun y => op (dq (ψ y.val.unop.snd))
      map_add' := fun y z => by
        change op (dq (ψ (y.val.unop.snd + z.val.unop.snd))) =
          op (dq (ψ y.val.unop.snd)) + op (dq (ψ z.val.unop.snd))
        refine unop_injective (TrivSqZeroExt.ext (Prod.ext ?_ ?_) ?_)
        · exact (add_zero (0 : R_142)).symm
        · exact map_add ψ _ _
        · exact (add_zero (0 : R_143N prm)).symm
      map_smul' := fun r y => by
        have hy := hTfst y.val y.property
        change op (dq (ψ (y.val.unop * r.unop).snd)) = r * op (dq (ψ y.val.unop.snd))
        refine unop_injective ?_
        change dq (ψ (y.val.unop * r.unop).snd) = dq (ψ y.val.unop.snd) * r.unop
        rw [dq_mul, R_143.snd_mul prm, hy]
        change dq (ψ ((0 : R_142) • r.unop.snd + r.unop.fst.2 • y.val.unop.snd)) = _
        rw [zero_smul, zero_add, map_smul, smul_eq_mul, mul_comm] }
  have hF : ∀ y : T, F y = op (dq (ψ y.val.unop.snd)) := fun _ => rfl
  have hn₀T : op n₀ ∈ T := Submodule.mem_span_singleton_self _
  have hFn₀ : F ⟨op n₀, hn₀T⟩ = op (dq 1) := by
    rw [hF]
    change op (dq (ψ (R_143.oneBar prm))) = _
    rw [show R_143.oneBar prm = Submodule.Quotient.mk 1 from rfl, hψ]
  have hdq0 : ∀ s : ℚ, op (dq s) = 0 → s = 0 := fun s hs => by
    have := congrArg (fun t : (R_143 prm)ᵐᵒᵖ => t.unop.fst.2) hs
    exact this
  have hsimple : IsSimpleModule (R_143 prm)ᵐᵒᵖ (LinearMap.range F) := by
    refine isSimpleModule_of_forall_span _ ?_ ?_
    · intro hc
      have : F ⟨op n₀, hn₀T⟩ ∈ LinearMap.range F := LinearMap.mem_range_self F _
      rw [hc, Submodule.mem_bot, hFn₀] at this
      exact one_ne_zero (hdq0 1 this)
    · rintro x ⟨y, rfl⟩ hx0
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact LinearMap.mem_range_self F y
      · rintro _ ⟨z, rfl⟩
        set s := ψ y.val.unop.snd
        set t := ψ z.val.unop.snd
        have hs : s ≠ 0 := fun h0 => hx0 (by
          rw [hF]
          change op (R_143.diag prm ((0 : R_142), s)) = 0
          rw [h0, show ((0 : R_142), (0 : ℚ)) = 0 from rfl, map_zero, op_zero])
        refine Submodule.mem_span_singleton.mpr ⟨op (dq (s⁻¹ * t)), ?_⟩
        rw [smul_eq_mul, hF, hF]
        refine unop_injective ?_
        change dq s * dq (s⁻¹ * t) = dq t
        rw [dq_mul]
        change dq (s * (s⁻¹ * t)) = dq t
        rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  obtain ⟨g, hg⟩ := h T F hsimple
  have h1 := hg (op n₀) hn₀T
  rw [hFn₀, ← mul_one (op n₀), ← smul_eq_mul, map_smul, smul_eq_mul] at h1
  have h2 := congrArg (fun t : (R_143 prm)ᵐᵒᵖ => t.unop.fst.2) h1
  change ((g 1).unop * n₀).fst.2 = 1 at h2
  rw [hn₀, R_143.mul_offDiag prm] at h2
  exact zero_ne_one h2

end DartLean
