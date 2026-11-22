module

public import DartLean.Slop.RingProperties.P_156.Def
public import Mathlib.RingTheory.Polynomial.Opposites

/-! # McCoy-ring tools

`McCoy.coeff_vanish`; `McCoy.not_right_of_no_right_annihilator` (P_156.right). `McCoy.sequential`
(Nielsen 2006 Lemma 3: semicommutative, powers of coefficients kill `R b` ⟹ `f * C r = 0`, `r ≠ 0`).
-/

@[expose] public section

namespace DartLean

namespace McCoy

open Polynomial

/-- **The leading-coefficient lemma for McCoy arguments.**

Suppose `c` is additive and `χ` a ring map into a commutative ring without zero divisors, and
that on every element satisfying `P` the *twisted* multiplicativity `c (u s) = χ s · c u` holds.
If `f g = 0` with every coefficient of `f` satisfying `P`, and some coefficient of `g` is not
killed by `χ`, then `c` kills every coefficient of `f`.

This is `R_185.coeff_vanish` (`Rings/R_185/Properties.lean`) with the ring, the target and the
side condition all made parameters. -/
theorem coeff_vanish {R : Type*} [Ring R] {A : Type*} [CommRing A] [NoZeroDivisors A]
    (c : R →+ A) (χ : R →+* A) (P : R → Prop)
    (hmul : ∀ u s : R, P u → c (u * s) = χ s * c u)
    {f g : Polynomial R} (hfP : ∀ i, P (f.coeff i)) (hfg : f * g = 0)
    {j₁ : ℕ} (hj₁ : χ (g.coeff j₁) ≠ 0) :
    ∀ i, c (f.coeff i) = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₁, hi₁⟩ := hcon
  set S := f.support.filter (fun i => c (f.coeff i) ≠ 0) with hSdef
  set T := g.support.filter (fun j => χ (g.coeff j) ≠ 0) with hTdef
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
  have hcS : ∀ i, i₀ < i → c (f.coeff i) = 0 := by
    intro i hlt
    by_contra hne
    have hmem : i ∈ S := by
      rw [hSdef, Finset.mem_filter]
      exact ⟨Polynomial.mem_support_iff.mpr (fun h => hne (by rw [h, map_zero])), hne⟩
    have := S.le_max' i hmem
    omega
  have hcT : ∀ j, j₀ < j → χ (g.coeff j) = 0 := by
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
  · rw [hmul _ _ (hfP i₀)] at hzero
    rcases mul_eq_zero.mp hzero with h | h
    · exact (Finset.mem_filter.mp hj₀T).2 h
    · exact (Finset.mem_filter.mp hi₀S).2 h
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rw [hmul _ _ (hfP i)]
    rcases lt_trichotomy i i₀ with h | h | h
    · rw [hcT j (by omega), zero_mul]
    · exact absurd (Prod.ext h (by omega)) hne
    · rw [hcS i h, mul_zero]

/-- `C x · Xⁱ · (C y · Xʲ) = C (x y) · Xⁱ⁺ʲ` — the only fact needed to expand a product of two
explicit polynomials over a noncommutative ring. -/
theorem cmul {R : Type*} [Ring R] (x y : R) (i j : ℕ) :
    (C x * X ^ i) * (C y * X ^ j) = C (x * y) * X ^ (i + j) := by
  rw [Polynomial.C_mul, pow_add]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, ← mul_assoc, Polynomial.X_pow_mul]

/-- **A criterion for the failure of the right-hand McCoy cell.**

`P_156.right R` is `P_156.left Rᵐᵒᵖ`, which unfolds to the *right* McCoy sentence for `R`:
whenever `f g = 0` with `f, g ≠ 0` in `R[X]`, some nonzero `r` satisfies `f · C r = 0`, i.e.
right-annihilates every coefficient of `f`.  So a pair `f g = 0` whose left factor's
coefficients have zero common right annihilator refutes the cell. -/
theorem not_right_of_no_right_annihilator {R : Type*} [Ring R] {f g : Polynomial R}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f * g = 0)
    (hann : ∀ r : R, (∀ j, f.coeff j * r = 0) → r = 0) :
    ¬ P_156.right R := by
  intro h
  set F := Polynomial.opRingEquiv R (MulOpposite.op g) with hF
  set G := Polynomial.opRingEquiv R (MulOpposite.op f) with hG
  have hFne : F ≠ 0 := by
    rw [hF]
    simpa using hg
  have hGne : G ≠ 0 := by
    rw [hG]
    simpa using hf
  have hFG : F * G = 0 := by
    rw [hF, hG, ← map_mul, ← MulOpposite.op_mul, hfg]
    simp
  obtain ⟨r, hr, hrG⟩ := h F G hFne hGne hFG
  refine hr ?_
  have hs : ∀ n, f.coeff n * r.unop = 0 := by
    intro n
    have := congrArg (fun p : Polynomial Rᵐᵒᵖ => p.coeff n) hrG
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_zero, hG] at this
    have hGc : (Polynomial.opRingEquiv R (MulOpposite.op f)).coeff n
        = MulOpposite.op (f.coeff n) := by simp
    rw [hGc] at this
    have := congrArg MulOpposite.unop this
    simpa using this
  have := hann r.unop hs
  exact MulOpposite.unop_injective (by simpa using this)

/-- **Nielsen's sequential construction** (P. P. Nielsen, *Semi-commutativity and the McCoy
condition*, J. Algebra 298 (2006) 134–141, Lemma 3). `R` semicommutative, `b ≠ 0`, and for every coefficient `f.coeff i` some power kills `R * b` from the left. Then some nonzero `r` (in `R * b`) is killed by every coefficient of `f`, i.e. `f * C r = 0`. -/
theorem sequential {R : Type*} [Ring R] (hsc : ∀ a b : R, a * b = 0 → ∀ x : R, a * x * b = 0)
    (f : R[X]) {b : R} (hb : b ≠ 0)
    (hnil : ∀ i, ∃ t : ℕ, ∀ x : R, (f.coeff i) ^ t * (x * b) = 0) :
    ∃ r : R, r ≠ 0 ∧ f * C r = 0 := by
  classical
  have step : ∀ i, ∃ x : R, x * b ≠ 0 ∧ ∀ i' < i, f.coeff i' * (x * b) = 0 := by
    intro i
    induction i with
    | zero => exact ⟨1, by simpa using hb, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ i ih =>
      obtain ⟨x, hx, hxk⟩ := ih
      set a := f.coeff i
      have hex : ∃ s, a ^ s * (x * b) = 0 := by
        obtain ⟨t, ht⟩ := hnil i; exact ⟨t, ht x⟩
      set s := Nat.find hex
      have hs : a ^ s * (x * b) = 0 := Nat.find_spec hex
      have hs0 : s ≠ 0 := by
        intro h; rw [h, pow_zero, one_mul] at hs; exact hx hs
      have hmin : a ^ (s - 1) * (x * b) ≠ 0 := Nat.find_min hex (by omega)
      refine ⟨a ^ (s - 1) * x, by rwa [mul_assoc], fun i' hi' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
      · rw [mul_assoc, ← mul_assoc]; exact hsc _ _ (hxk i' h) _
      · subst h
        rw [mul_assoc, ← mul_assoc, ← pow_succ', show s - 1 + 1 = s by omega]; exact hs
  obtain ⟨x, hx, hxk⟩ := step (f.natDegree + 1)
  refine ⟨x * b, hx, ?_⟩
  ext j
  rw [coeff_mul_C, coeff_zero]
  by_cases hj : j < f.natDegree + 1
  · exact hxk j hj
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

end McCoy

end DartLean
