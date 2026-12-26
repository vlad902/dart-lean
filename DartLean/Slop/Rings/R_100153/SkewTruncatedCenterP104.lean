module

public import DartLean.Slop.Rings.R_100153.SkewTruncatedCenter
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingTheorems.T_74

@[expose] public section

/-! # `ℂ[π; conj]/(π³)` is distributive, its centre is not

`W = ℂ[π; conj]/(π³)` (`DartLean/Slop/Rings/R_100153/SkewTruncatedCenter.lean`) is left uniserial,
hence left distributive (`DartLean.T_74`). Its centre `ℝ ⊕ ℂπ²` is not distributive: `ℂπ²` is a
square-zero ideal on which the centre acts through its real constant term, so it is a
two-dimensional `ℝ`-space and the three lines `ℝπ²`, `ℝiπ²`, `ℝ(1 - i)π²` violate distributivity:

`(π²) ⊓ ((iπ²) ⊔ ((1 - i)π²)) = (π²)`, while `(π²) ⊓ (iπ²) = (π²) ⊓ ((1 - i)π²) = 0`. -/

universe u

namespace DartLean

namespace R_100153

open ComplexConjugate W

/-- The central element `w π²`. -/
def top (w : ℂ) : R_100154 := ⟨⟨0, 0, w⟩, mem_center_top w⟩

theorem mem_span_top {w : ℂ} {x : R_100154} (hx : x ∈ Ideal.span {top w}) :
    ∃ t : ℂ, conj t = t ∧ (x : W) = ⟨0, 0, t * w⟩ := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  exact ⟨(r : W).a, conj_a_of_mem_center r.property, by ext <;> simp [top]⟩

/-- Two central lines `ℝ w π²`, `ℝ w' π²` meet trivially when `w' / w` is not real. -/
theorem inf_span_top_eq_bot {w w' : ℂ} (h : conj w * w' ≠ w * conj w') :
    Ideal.span {top w} ⊓ Ideal.span {top w'} = ⊥ := by
  refine eq_bot_iff.mpr fun x ⟨hx, hx'⟩ => ?_
  obtain ⟨t, ht, hxt⟩ := mem_span_top hx
  obtain ⟨s, hs, hxs⟩ := mem_span_top hx'
  have hc : t * w = s * w' := by
    simpa using congrArg W.c (hxt.symm.trans hxs)
  have hc' := congrArg conj hc
  simp only [map_mul, ht, hs] at hc'
  -- `t (w conj w' - conj w w') = 0` after eliminating `s`.
  have ht0 : t = 0 := by
    by_contra ht0
    apply h
    have e1 : t * w * conj w' = s * w' * conj w' := by rw [hc]
    have e2 : t * conj w * w' = s * conj w' * w' := by rw [hc']
    have : t * (w * conj w' - conj w * w') = 0 := by linear_combination e1 - e2
    have := (mul_eq_zero.mp this).resolve_left ht0
    linear_combination -this
  refine (Submodule.mem_bot _).mpr (Subtype.ext ?_)
  rw [hxt, ht0]
  ext <;> simp

end R_100153

open R_100153 ComplexConjugate in
/-- **The centre of `W` is not distributive.** -/
theorem not_P_104_left_R_100154 : ¬ P_104.left R_100154 := fun h => by
  have h := h (Ideal.span {top 1}) (Ideal.span {top Complex.I})
    (Ideal.span {top (1 - Complex.I)})
  have hI : conj (1 : ℂ) * Complex.I ≠ 1 * conj Complex.I := by
    simp only [map_one, one_mul, Complex.conj_I]
    intro e
    exact Complex.I_ne_zero (by linear_combination e / 2)
  have hK : conj (1 : ℂ) * (1 - Complex.I) ≠ 1 * conj (1 - Complex.I) := by
    simp only [map_one, one_mul, map_sub, Complex.conj_I]
    intro e
    exact Complex.I_ne_zero (by linear_combination -e / 2)
  rw [inf_span_top_eq_bot hI, inf_span_top_eq_bot hK, bot_sup_eq] at h
  have hsum : top 1 = top Complex.I + top (1 - Complex.I) := by
    apply Subtype.ext
    ext <;> simp [top]
  have hmem : top 1 ∈ Ideal.span {top 1} ⊓
      (Ideal.span {top Complex.I} ⊔ Ideal.span {top (1 - Complex.I)}) :=
    ⟨Ideal.subset_span rfl, hsum ▸ Submodule.add_mem_sup (Ideal.subset_span rfl)
      (Ideal.subset_span rfl)⟩
  rw [h, Ideal.mem_bot] at hmem
  simpa [top] using congrArg (fun z : R_100154 => (z : W).c) hmem

/-- `Z(W)` is not distributive, at every universe level. -/
theorem R_100154.not_P_104_left_ulift : ¬ P_104.left (ULift.{u} R_100154) := fun h =>
  not_P_104_left_R_100154 (P_104.ulift_iff.mp h)

namespace R_100153

open ComplexConjugate W

/-- **`W` is distributive** (it is uniserial). -/
theorem P_104_ulift_W : P_104.left (ULift.{u} W) := DartLean.T_74 P_76_ulift_W

end R_100153

end DartLean
