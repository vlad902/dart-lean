module

public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.Rings.R_80.RankOne
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

namespace R_80

variable {prm : R_80.Param.{u}}

/-- The first standard basis vector of `Z`, `(e₀, 0)`. -/
noncomputable def z₀ (prm : R_80.Param.{u}) : Z_80 prm := ((Pi.single 0 1 : X_80 prm), 0)

theorem z₀_ne_zero : z₀ prm ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : Z_80 prm => z.1 0) h
  simp [z₀] at h1

/-- `E₀₀` acts as the rank-one map `w ↦ w₁(0) • (e₀, 0)`. -/
theorem mu00_apply (w : Z_80 prm) : (mu prm 0 0).val w = w.1 0 • z₀ prm := rfl

/-- Every element of the **left** ideal `B·E₀₀` is the rank-one map `w ↦ w₁(0) • v` for a single
`v ∈ Z`, and every `v` occurs. -/
theorem mul_mu00_apply (c : R_80 prm) (w : Z_80 prm) :
    (c * mu prm 0 0).val w = w.1 0 • c.val (z₀ prm) := by
  change c.val ((mu prm 0 0).val w) = _
  rw [mu00_apply, map_smul]

/-- Every element of the **right** ideal `E₀₀·B` is the rank-one map `w ↦ μ(w) • (e₀, 0)` with
`μ w = (b w)₁(0)` the `0`-th row of the top blocks of `b`. -/
theorem mu00_mul_apply (b : R_80 prm) (w : Z_80 prm) :
    (mu prm 0 0 * b).val w = (b.val w).1 0 • z₀ prm := by
  change (mu prm 0 0).val (b.val w) = _
  rw [mu00_apply]

/-- **`B·E₀₀` is a minimal left ideal.**  If `0 ≠ z = c E₀₀`, then `z : w ↦ w₁(0) • v` with
`v = c (e₀, 0) ≠ 0`; transitivity of `B` on `Z ∖ {0}` gives `f ∈ B` with `f v = (e₀, 0)`, and
then `f z = E₀₀`. -/
theorem isAtom_span_mu00 (prm : R_80.Param.{u}) :
    IsAtom (Ideal.span ({mu prm 0 0} : Set (R_80 prm))) := by
  classical
  refine isAtom_span_singleton_of_regenerates (mu_ne_zero 0 0) fun z hz hz0 => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hz
  rw [smul_eq_mul] at hc
  have hv0 : c.val (z₀ prm) ≠ 0 := by
    intro h
    refine hz0 ?_
    rw [← hc]
    exact Subtype.ext (LinearMap.ext fun w => by rw [mul_mu00_apply, h, smul_zero]; rfl)
  obtain ⟨f, hfm, hf⟩ := exists_mem_sub_apply_eq hv0 (z₀ prm)
  refine Submodule.mem_span_singleton.2 ⟨⟨f, hfm⟩, ?_⟩
  rw [smul_eq_mul, ← hc]
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  change f ((c * mu prm 0 0).val w) = (mu prm 0 0).val w
  rw [mul_mu00_apply, map_smul, hf, mu00_apply]

/-- **`E₀₀·B` is a minimal right ideal.**  If `0 ≠ z = E₀₀ b`, then `z : w ↦ μ(w) • (e₀, 0)` with
`μ ≠ 0`; rescaling a vector `w₀` with `μ w₀ ≠ 0` to `w₁` with `μ w₁ = 1`, the rank-one element
`rX 0 w₁ ∈ B` satisfies `z · rX 0 w₁ = E₀₀`. -/
theorem isAtom_span_mu00_op (prm : R_80.Param.{u}) :
    IsAtom (Ideal.span ({MulOpposite.op (mu prm 0 0)} : Set (R_80 prm)ᵐᵒᵖ)) := by
  classical
  refine isAtom_span_singleton_of_regenerates
    (fun h => mu_ne_zero 0 0 (MulOpposite.op_injective h)) fun z hz hz0 => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hz
  rw [smul_eq_mul] at hc
  set b : R_80 prm := c.unop with hb
  have hzeq : z = MulOpposite.op (mu prm 0 0 * b) := by rw [← hc]; rfl
  have hne : mu prm 0 0 * b ≠ 0 := by
    intro h
    exact hz0 (by rw [hzeq, h]; rfl)
  obtain ⟨w₀, hw₀⟩ := exists_apply_ne_zero hne
  have hμ : (b.val w₀).1 0 ≠ 0 := by
    intro h
    rw [mu00_mul_apply, h, zero_smul] at hw₀
    exact hw₀ rfl
  set w₁ : Z_80 prm := ((b.val w₀).1 0)⁻¹ • w₀ with hw₁
  have hμ1 : (b.val w₁).1 0 = 1 := by
    rw [hw₁, map_smul]
    change ((b.val w₀).1 0)⁻¹ * (b.val w₀).1 0 = 1
    exact inv_mul_cancel₀ hμ
  refine Submodule.mem_span_singleton.2
    ⟨MulOpposite.op (⟨rX prm 0 w₁, rX_mem 0 w₁⟩ : R_80 prm), ?_⟩
  rw [smul_eq_mul, hzeq]
  refine congrArg MulOpposite.op (Subtype.ext (LinearMap.ext fun w => ?_))
  change (mu prm 0 0 * b).val (rX prm 0 w₁ w) = (mu prm 0 0).val w
  rw [rX_apply, map_smul, mu00_mul_apply, hμ1, one_smul, mu00_apply]

end R_80

end DartLean
