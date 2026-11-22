module

public import Mathlib.Algebra.Polynomial.Coeff

/-! # Twisted coefficient-vanishing lemma

`McCoy.coeff_vanish_twisted`: leading-coefficient lemma with three additive maps `c(u s) = d s · e
u` on predicates P (f-coeffs), Q (g-coeffs); for Armendariz/McCoy.
-/

@[expose] public section

namespace DartLean

namespace McCoy

open Polynomial

/-- **A three-map leading-coefficient lemma.**

Let `c, d, e : R →+ A` be additive maps into a commutative ring without zero divisors, and
suppose `c (u s) = d s · e u` whenever `u` satisfies `P` and `s` satisfies `Q`.  If `f g = 0`
with all coefficients of `f` in `P` and all coefficients of `g` in `Q`, and `d` does not kill
some coefficient of `g`, then `e` kills every coefficient of `f`.

(`McCoy.coeff_vanish` in `DartLean/Slop/Annihilators/McCoyTools.lean` is the case `c = e`, `d` a ring map,
`Q = ⊤`.)  In effect: the polynomials `Σ e(fᵢ) Xⁱ` and `Σ d(gⱼ) Xʲ` over `A` multiply to zero. -/
theorem coeff_vanish_twisted {R : Type*} [Ring R] {A : Type*} [CommRing A] [NoZeroDivisors A]
    (c d e : R →+ A) (P Q : R → Prop)
    (hmul : ∀ u s : R, P u → Q s → c (u * s) = d s * e u)
    {f g : Polynomial R} (hfP : ∀ i, P (f.coeff i)) (hgQ : ∀ j, Q (g.coeff j))
    (hfg : f * g = 0) {j₁ : ℕ} (hj₁ : d (g.coeff j₁) ≠ 0) :
    ∀ i, e (f.coeff i) = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₁, hi₁⟩ := hcon
  set S := f.support.filter (fun i => e (f.coeff i) ≠ 0) with hSdef
  set T := g.support.filter (fun j => d (g.coeff j) ≠ 0) with hTdef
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
  have hcS : ∀ i, i₀ < i → e (f.coeff i) = 0 := by
    intro i hlt
    by_contra hne
    have hmem : i ∈ S := by
      rw [hSdef, Finset.mem_filter]
      exact ⟨Polynomial.mem_support_iff.mpr (fun h => hne (by rw [h, map_zero])), hne⟩
    have := S.le_max' i hmem
    omega
  have hcT : ∀ j, j₀ < j → d (g.coeff j) = 0 := by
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
  · rw [hmul _ _ (hfP i₀) (hgQ j₀)] at hzero
    rcases mul_eq_zero.mp hzero with h | h
    · exact (Finset.mem_filter.mp hj₀T).2 h
    · exact (Finset.mem_filter.mp hi₀S).2 h
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rw [hmul _ _ (hfP i) (hgQ j)]
    rcases lt_trichotomy i i₀ with h | h | h
    · rw [hcT j (by omega), zero_mul]
    · exact absurd (Prod.ext h (by omega)) hne
    · rw [hcS i h, mul_zero]

end McCoy

end DartLean
