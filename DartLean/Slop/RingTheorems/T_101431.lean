module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.Injectivity.PInjective
import Mathlib.LinearAlgebra.Projection

@[expose] public section

namespace DartLean

/-! # Opposite Bézout and continuity imply principal injectivity

Conditions C1 and C2 extend the inverse of any endomorphism on a submodule where it is
injective. Opposite Bézout supplies a common right multiple with the required annihilator.
-/

private theorem pinjective_of_continuous_of_op_bezout {R : Type*} [Ring R]
    (hcont : P_92.left R) (hbez : P_67.right R) : P_95.left R := by
  classical
  let _ : IsBezout Rᵐᵒᵖ := hbez
  apply (P_95_iff R).2
  intro a b hab
  let I : Ideal Rᵐᵒᵖ := Ideal.span {MulOpposite.op a, MulOpposite.op b}
  have hfg : I.FG := Submodule.fg_span (Set.toFinite _)
  obtain ⟨d', hd⟩ := IsBezout.isPrincipal_of_FG I hfg
  let d : R := d'.unop
  have haI : MulOpposite.op a ∈ I := Ideal.subset_span (by simp)
  have hbI : MulOpposite.op b ∈ I := Ideal.subset_span (by simp)
  rw [hd] at haI hbI
  obtain ⟨x', hx'⟩ := Submodule.mem_span_singleton.mp haI
  obtain ⟨y', hy'⟩ := Submodule.mem_span_singleton.mp hbI
  have hx : d * x'.unop = a := congrArg MulOpposite.unop hx'
  have hy : d * y'.unop = b := congrArg MulOpposite.unop hy'
  have hkill (z : R) (hz : z * a = 0) : z * d = 0 := by
    have hdI : d' ∈ I := hd ▸ Ideal.subset_span (Set.mem_singleton _)
    have hle : I ≤ (LinearMap.mulRight Rᵐᵒᵖ (MulOpposite.op z)).ker := by
      apply Ideal.span_le.mpr
      intro w hw
      change w = MulOpposite.op a ∨ w = MulOpposite.op b at hw
      rcases hw with rfl | rfl
      · exact MulOpposite.unop_injective hz
      · exact MulOpposite.unop_injective (hab z hz)
    exact congrArg MulOpposite.unop (hle hdI)
  let K : Ideal R := Ideal.span {d}
  obtain ⟨D, hD, hKD, hess⟩ := hcont.1 K
  let f := (LinearMap.mulRight R x'.unop).comp D.subtype
  have hf : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply Subtype.ext
    by_contra hv0
    obtain ⟨r, hr0, hrK⟩ := exists_smul_mem_of_isEssentialIn ⟨hKD, hess⟩ v.property hv0
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hrK
    have hvx : (v : R) * x'.unop = 0 := hv
    have hza : z * a = 0 := by
      rw [← hx, ← mul_assoc, show z * d = r * (v : R) from hz, mul_assoc, hvx, mul_zero]
    exact hr0 (hz ▸ hkill z hza)
  let E := LinearEquiv.ofInjective f hf
  obtain ⟨D', hD'⟩ := hcont.2 f.range D hD ⟨E.symm⟩
  let g := D.subtype.comp (E.symm.toLinearMap.comp (Submodule.projectionOnto f.range D' hD'))
  have hdD : d ∈ D := hKD (Ideal.subset_span (Set.mem_singleton _))
  have hga : g a = d := by
    change (E.symm (Submodule.projectionOnto f.range D' hD' a) : R) = d
    rw [← show (E ⟨d, hdD⟩ : R) = a from hx, Submodule.projectionOnto_apply_left]
    simp
  have hg_mul : a * g 1 = d := by
    simpa only [smul_eq_mul, mul_one, hga] using (g.map_smul a (1 : R)).symm
  exact ⟨g 1 * y'.unop, by rw [← mul_assoc, hg_mul, hy]⟩

/-- A left Bézout right continuous ring is right principally injective. -/
@[dart_ring_theorem]
theorem T_101431 {R : Type*} [Ring R] :
    P_67.left R ∧ P_92.right R → P_95.right R :=
  fun ⟨hb, hc⟩ =>
    pinjective_of_continuous_of_op_bezout hc (P_67.well_defined (RingEquiv.opOp R) hb)

end DartLean
