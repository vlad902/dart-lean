module

public import DartLean.Slop.RingTheorems.T_101421.Selectors
public import DartLean.Slop.RingTheorems.T_101423
public import DartLean.Slop.RingTheorems.T_100046
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

/-! # A left hereditary right CS ring is right nonsingular and right Goldie

An infinite-dimensional right summand would supply two successive singular
elements between orthogonal summands. The CS condition then produces strict growth
of left annihilators along right multiples of the first element, contradicting
Bass stabilization at a right singular element. Finite right uniform dimension and
left Rickartness give right nonsingularity via Small's theorem. The Goldie conclusion
adds the right annihilator chain condition to the finite-dimension conclusion.

The crossed-sided statement uses this proof. The corresponding result in
Dung–Huynh–Smith–Wisbauer, *Extending Modules*, Corollary 10.6(1), assumes heredity
and extending on the same side.
-/

namespace DartLean

open MulOpposite HereditaryCS

variable {R : Type*} [Ring R]

private theorem finite_of_hereditary_cs (hR : IsLeftHereditaryRing R)
    (hcs : IsCSRing Rᵐᵒᵖ) : P_85.right R := by
  rintro ⟨U, hU, hInd⟩
  have hspan : (Ideal.span {op (1 : R)} : Ideal Rᵐᵒᵖ) = ⊤ := by simp
  have hinf : InfiniteIn (Ideal.span {op (1 : R)}) :=
    ⟨U, hU, hInd, fun n => hspan.symm ▸ le_top⟩
  obtain ⟨k₁, b₀, hk₁, -, -, hi₁, -, hb₀Z, -, -, hann₀⟩ :=
    exists_singular_edge hR hcs IsIdempotentElem.one hinf
  obtain ⟨k₂, b₁, hk₂, h₁₂, h₂₁, hi₂, -, hb₁Z, -, hb₁, hann₁⟩ :=
    exists_singular_edge hR hcs hk₁ hi₁
  obtain ⟨k₃, _, hk₃, h₂₃, h₃₂, -, hne, -, -, -, -⟩ :=
    exists_singular_edge hR hcs hk₂ hi₂
  let d₁ := k₁ - k₂
  let d₂ := k₂ - k₃
  have hd₁ : IsIdempotentElem d₁ := sub_idem hk₁ hk₂ h₁₂ h₂₁
  have hd₂ : IsIdempotentElem d₂ := sub_idem hk₂ hk₃ h₂₃ h₃₂
  have h₁₃ : k₁*k₃=k₃ := by
    calc k₁*k₃ = k₁*(k₂*k₃) := by rw [h₂₃]
      _ = k₃ := by rw [← mul_assoc, h₁₂, h₂₃]
  have h₃₁ : k₃*k₁=k₃ := by
    calc k₃*k₁ = (k₃*k₂)*k₁ := by rw [h₃₂]
      _ = k₃ := by rw [mul_assoc, h₂₁, h₃₂]
  have hd₁₂ : d₁*d₂=0 := by
    dsimp [d₁, d₂]
    rw [sub_mul, mul_sub, mul_sub, h₁₂, h₁₃, hk₂.eq, h₂₃, sub_self]
  have hd₂₁ : d₂*d₁=0 := by
    dsimp [d₁, d₂]
    rw [sub_mul, mul_sub, mul_sub, h₂₁, h₃₁, hk₂.eq, h₃₂, sub_self, sub_self, sub_zero]
  have hd₁k₁ : d₁*k₁=d₁ := by dsimp [d₁]; rw [sub_mul, hk₁.eq, h₂₁]
  have hd₂k₂ : d₂*k₂=d₂ := by dsimp [d₂]; rw [sub_mul, hk₂.eq, h₃₂]
  let w := d₁*b₀
  let z := d₂*b₁
  have hw₁ : d₁*w=w := by dsimp [w]; rw [← mul_assoc, hd₁.eq]
  have hz₂ : d₂*z=z := by dsimp [z]; rw [← mul_assoc, hd₂.eq]
  have hzd₁ : z*d₁=z := by dsimp [z]; rw [mul_assoc, hb₁]
  have hz₀ : z ≠ 0 := by
    intro h
    have hd₂0 := (hann₁ d₂).mp h
    rw [hd₂k₂] at hd₂0
    exact hne ((sub_eq_zero.mp hd₂0).symm)
  have hzw : z*w ≠ 0 := by
    change z * (d₁*b₀) ≠ 0
    rw [← mul_assoc, hzd₁]
    intro h
    apply hz₀
    calc z = z*d₁ := hzd₁.symm
      _ = z*(d₁*k₁) := by rw [hd₁k₁]
      _ = 0 := by rw [← mul_assoc, hzd₁, (hann₀ z).mp h]
  have hwZ : op w ∈ singularIdeal Rᵐᵒᵖ := (singularIdeal Rᵐᵒᵖ).mul_mem_right _ _ hb₀Z
  have hzZ : op z ∈ singularIdeal Rᵐᵒᵖ := (singularIdeal Rᵐᵒᵖ).mul_mem_right _ _ hb₁Z
  let J := (singularIdeal Rᵐᵒᵖ).unop.asIdeal
  have hwJ : w ∈ J := TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.mem_unop_iff.mpr hwZ)
  refine HereditaryProductAnnihilators.not_strict_growth_of_successors hR J
    (eq_bot_of_rightSingular_smul_ideal hR) (fun v => d₁*v=v ∧ z*v≠0) hwJ ⟨hw₁, hzw⟩ ?_
  rintro v ⟨hv₁, hzv⟩
  obtain ⟨t, ht, x, hx, hxt⟩ :=
    exists_strict_cs_singular_product hR hcs hd₁ hd₂ hd₁₂ hd₂₁ hzZ hz₂ hv₁ hzv
  exact ⟨t, ⟨by rw [← mul_assoc, hv₁], ht⟩, x, hx, hxt⟩

/-- Left hereditary right CS rings are right nonsingular and right Goldie. -/
@[dart_ring_theorem]
theorem T_101421 : P_70.left R ∧ P_110.right R → P_73.right R ∧ P_86.right R := by
  rintro ⟨hR, hcs⟩
  have hfin := finite_of_hereditary_cs hR (isCSRing_of_P_110 hcs)
  have hns : P_73.right R := nonsingular_of_finite
    (isLeftRickartRing_of_isLeftHereditaryRing hR) hfin
  exact ⟨hns, T_100046 ⟨hfin, hns⟩⟩

/-- Right hereditary left CS rings are left nonsingular and left Goldie. -/
theorem T_101421_mirror : P_70.right R ∧ P_110.left R → P_73.left R ∧ P_86.left R := by
  rintro ⟨hR, hcs⟩
  obtain ⟨hns, hGoldie⟩ :=
    T_101421 (R := Rᵐᵒᵖ) ⟨hR, RingProperty.right_op_of_left R hcs⟩
  exact ⟨(RingProperty.left_iff_right_op (P := P_73) R).mpr hns,
    (RingProperty.left_iff_right_op (P := P_86) R).mpr hGoldie⟩

end DartLean
