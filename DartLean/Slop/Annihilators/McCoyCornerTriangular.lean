module

public import DartLean.Slop.RingProperties.P_156.Def
public import Mathlib.RingTheory.Polynomial.Opposites
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Logic.Equiv.PartialEquiv

@[expose] public section

/-! # McCoy tools for triangular rings

Two general lemmas used by the right McCoy argument for `R_100156`
(`DartLean/Slop/Rings/R_100156/Def.lean`) and elsewhere: `coeff_vanish_right`, the mirror of
`McCoy.coeff_vanish`, and `P_156_right_of`, which turns the right McCoy sentence into
`P_156.right`. -/

namespace DartLean

namespace McCoyCorner

open Polynomial

/-- **Mirror of `McCoy.coeff_vanish`.** If `c (s u) = χ s · c u` for every `u` satisfying `P`,
`f g = 0`, every coefficient of `g` satisfies `P` and some coefficient of `f` is not killed by
`χ`, then `c` kills every coefficient of `g`. -/
theorem coeff_vanish_right {R : Type*} [Ring R] {A : Type*} [CommRing A] [NoZeroDivisors A]
    (c : R →+ A) (χ : R →+* A) (P : R → Prop)
    (hmul : ∀ s u : R, P u → c (s * u) = χ s * c u)
    {f g : Polynomial R} (hgP : ∀ j, P (g.coeff j)) (hfg : f * g = 0)
    {i₁ : ℕ} (hi₁ : χ (f.coeff i₁) ≠ 0) :
    ∀ j, c (g.coeff j) = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j₁, hj₁⟩ := hcon
  set S := f.support.filter (fun i => χ (f.coeff i) ≠ 0) with hSdef
  set T := g.support.filter (fun j => c (g.coeff j) ≠ 0) with hTdef
  have hi₁S : i₁ ∈ S := by
    rw [hSdef, Finset.mem_filter]
    exact ⟨Polynomial.mem_support_iff.mpr (fun h => hi₁ (by rw [h, map_zero])), hi₁⟩
  have hj₁T : j₁ ∈ T := by
    rw [hTdef, Finset.mem_filter]
    exact ⟨Polynomial.mem_support_iff.mpr (fun h => hj₁ (by rw [h, map_zero])), hj₁⟩
  set i₀ := S.max' ⟨i₁, hi₁S⟩ with hi₀
  set j₀ := T.max' ⟨j₁, hj₁T⟩ with hj₀
  have hi₀S : i₀ ∈ S := S.max'_mem _
  have hj₀T : j₀ ∈ T := T.max'_mem _
  have hcS : ∀ i, i₀ < i → χ (f.coeff i) = 0 := by
    intro i hlt
    by_contra hne
    have hmem : i ∈ S := by
      rw [hSdef, Finset.mem_filter]
      exact ⟨Polynomial.mem_support_iff.mpr (fun h => hne (by rw [h, map_zero])), hne⟩
    have := S.le_max' i hmem
    omega
  have hcT : ∀ j, j₀ < j → c (g.coeff j) = 0 := by
    intro j hlt
    by_contra hne
    have hmem : j ∈ T := by
      rw [hTdef, Finset.mem_filter]
      exact ⟨Polynomial.mem_support_iff.mpr (fun h => hne (by rw [h, map_zero])), hne⟩
    have := T.le_max' j hmem
    omega
  have hzero : c ((f * g).coeff (i₀ + j₀)) = 0 := by rw [hfg]; simp
  rw [Polynomial.coeff_mul, map_sum] at hzero
  rw [Finset.sum_eq_single_of_mem ((i₀, j₀) : ℕ × ℕ) (Finset.mem_antidiagonal.mpr rfl)] at hzero
  · rw [hmul _ _ (hgP j₀)] at hzero
    rcases mul_eq_zero.mp hzero with h | h
    · exact (Finset.mem_filter.mp hi₀S).2 h
    · exact (Finset.mem_filter.mp hj₀T).2 h
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rw [hmul _ _ (hgP j)]
    rcases lt_trichotomy i i₀ with h | h | h
    · rw [hcT j (by omega), mul_zero]
    · exact absurd (Prod.ext h (by omega)) hne
    · rw [hcS i h, zero_mul]

/-- The right McCoy sentence for `R` gives `P_156.right R` (copy of `R_97McCoy.P_156_right_of`). -/
theorem P_156_right_of {R : Type*} [Ring R]
    (h : ∀ f g : R[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : R, r ≠ 0 ∧ ∀ i, f.coeff i * r = 0) :
    P_156.right R := by
  intro F G hF hG hFG
  set f : R[X] := ((opRingEquiv R).symm G).unop with hf
  set g : R[X] := ((opRingEquiv R).symm F).unop with hg
  have hf0 : f ≠ 0 := fun h0 => hG (by
    rw [← (opRingEquiv R).apply_symm_apply G, ← MulOpposite.op_unop ((opRingEquiv R).symm G),
      ← hf, h0, MulOpposite.op_zero, map_zero])
  have hg0 : g ≠ 0 := fun h0 => hF (by
    rw [← (opRingEquiv R).apply_symm_apply F, ← MulOpposite.op_unop ((opRingEquiv R).symm F),
      ← hg, h0, MulOpposite.op_zero, map_zero])
  have hfg : f * g = 0 := by
    rw [hf, hg, ← MulOpposite.unop_mul, ← map_mul, hFG, map_zero, MulOpposite.unop_zero]
  obtain ⟨r, hr, hfr⟩ := h f g hf0 hg0 hfg
  refine ⟨MulOpposite.op r, by simpa using hr, ?_⟩
  ext i
  rw [coeff_C_mul, coeff_zero]
  have hG : G = opRingEquiv R (MulOpposite.op f) := by
    rw [hf, MulOpposite.op_unop, RingEquiv.apply_symm_apply]
  rw [hG, coeff_opRingEquiv, MulOpposite.unop_op, ← MulOpposite.op_mul, hfr i,
    MulOpposite.op_zero]

end McCoyCorner

end DartLean
