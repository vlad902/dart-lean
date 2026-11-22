module

public import DartLean.Slop.Rings.R_115.P_78

@[expose] public section

/-! # Toolkit for Dischinger–Müller's ring `RING_000115`

Shared lemmas for the `R_115` cells: `S = K[[X; α]]` is a domain, `ker β ≠ 0`, the top-degree
formulas for the two actions (4), (5) on `E = [X⁻¹]K`, degree bounds, and `fst : R → S` as a ring
hom.  Dischinger–Müller, *Left PF is not right PF*, Comm. Algebra **14** (1986), 1223–1227. -/

namespace DartLean

open Finset

/-! ### Vanishing convolutions over a domain -/

section Conv

variable {A : Type*} [Ring A] [NoZeroDivisors A]

omit [NoZeroDivisors A] in
theorem coeff_sum_monomial_range (a : ℕ → A) (N : ℕ) (ha : ∀ i, N < i → a i = 0) (j : ℕ) :
    (∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (a i)).coeff j = a j := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [ha j (by simp at h; omega)]

/-- If the convolution of two finitely supported sequences over a domain vanishes, one of them
vanishes (`A[t]` is a domain). -/
theorem conv_eq_zero (a b : ℕ → A) (N : ℕ) (ha : ∀ i, N < i → a i = 0)
    (hb : ∀ j, N < j → b j = 0)
    (h : ∀ k, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, a x.1 * b x.2 = 0) :
    (∀ i, a i = 0) ∨ (∀ j, b j = 0) := by
  set p := ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (a i)
  set q := ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (b i)
  have hp : ∀ j, p.coeff j = a j := coeff_sum_monomial_range a N ha
  have hq : ∀ j, q.coeff j = b j := coeff_sum_monomial_range b N hb
  have hpq : p * q = 0 := by
    ext k
    rw [Polynomial.coeff_mul, Polynomial.coeff_zero, ← h k]
    exact Finset.sum_congr rfl fun x _ => by rw [hp, hq]
  rcases mul_eq_zero.mp hpq with h0 | h0
  · exact Or.inl fun i => by rw [← hp i, h0, Polynomial.coeff_zero]
  · exact Or.inr fun j => by rw [← hq j, h0, Polynomial.coeff_zero]

/-- `conv_eq_zero` with the factors written in the other order. -/
theorem conv_eq_zero' (a b : ℕ → A) (N : ℕ) (ha : ∀ i, N < i → a i = 0)
    (hb : ∀ j, N < j → b j = 0)
    (h : ∀ k, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, a x.2 * b x.1 = 0) :
    (∀ i, a i = 0) ∨ (∀ j, b j = 0) := by
  refine conv_eq_zero a b N ha hb fun k => ?_
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact h k

end Conv

namespace LeftSkewPowerSeries

variable {A : Type*} [Ring A] {α : A →+* A}

/-- The order of a nonzero skew power series. -/
theorem exists_order {f : LeftSkewPowerSeries A α} (hf : f ≠ 0) :
    ∃ a, f.coeff a ≠ 0 ∧ ∀ i < a, f.coeff i = 0 := by
  classical
  have hP : ∃ a, f.coeff a ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LeftSkewPowerSeries.ext fun n => by simpa using h n)
  exact ⟨Nat.find hP, Nat.find_spec hP, fun i hi => by
    by_contra h; exact Nat.find_min hP hi h⟩

/-- The lowest-order coefficient of a product. -/
theorem coeff_mul_order {f g : LeftSkewPowerSeries A α} {a b : ℕ}
    (hf : ∀ i < a, f.coeff i = 0) (hg : ∀ j < b, g.coeff j = 0) :
    (f * g).coeff (a + b) = f.coeff a * (⇑α)^[a] (g.coeff b) := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rcases lt_or_ge i a with hi | hi
    · simp [hf i hi]
    · have hj : j < b := by
        rcases lt_or_ge j b with hj | hj
        · exact hj
        · exact absurd (by simp only [Prod.mk.injEq]; omega) hne
      simp [hg j hj]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (rfl : a + b = a + b)) h

/-- **`A[[x; α]]` is a domain** when `A` is one and `α` is injective. -/
theorem noZeroDivisors [NoZeroDivisors A] (hα : Function.Injective α) :
    NoZeroDivisors (LeftSkewPowerSeries A α) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    by_contra h
    push Not at h
    obtain ⟨a, ha, ha'⟩ := exists_order h.1
    obtain ⟨b, hb, hb'⟩ := exists_order h.2
    have := coeff_mul_order (α := α) ha' hb'
    rw [hfg, coeff_zero] at this
    rcases mul_eq_zero.mp this.symm with h0 | h0
    · exact ha h0
    · exact hb ((hα.iterate a) (by rw [h0, _root_.iterate_map_zero]))

end LeftSkewPowerSeries

namespace SkewInversePoly

variable {K : Type*} [Field K] {α : K →+* K} {β : AlphaSection K α}

/-- A nonzero element of `E` has a top index. -/
theorem exists_top {e : SkewInversePoly K α β} (he : e ≠ 0) :
    ∃ M, e.coeff M ≠ 0 ∧ ∀ j, M < j → e.coeff j = 0 := by
  classical
  have hP : ∃ h, ∀ j, h < j → e.coeff j = 0 :=
    ⟨e.bound, fun j hj => coeff_eq_zero_of_bound_lt hj⟩
  refine ⟨Nat.find hP, ?_, Nat.find_spec hP⟩
  intro hz
  rcases Nat.eq_zero_or_pos (Nat.find hP) with h00 | hpos
  · refine he (SkewInversePoly.ext fun j => ?_)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [← h00]; simpa using hz
    · simpa using Nat.find_spec hP j (by omega)
  · refine Nat.find_min hP (show Nat.find hP - 1 < Nat.find hP by omega) fun j hj => ?_
    rcases (show j = Nat.find hP ∨ Nat.find hP < j by omega) with rfl | hj'
    · exact hz
    · exact Nat.find_spec hP j hj'

/-- Top-degree formula for (4): `(s · e)_M = αᴹ(s₀) e_M` when `e` vanishes above `M`. -/
theorem coeff_leftAct_top (s : LeftSkewPowerSeries K α) {e : SkewInversePoly K α β} {M : ℕ}
    (hM : ∀ j, M < j → e.coeff j = 0) :
    (leftAct s e).coeff M = (⇑α)^[M] (s.coeff 0) * e.coeff M := by
  rw [coeff_leftAct s hM, Finset.sum_eq_single 0]
  · simp
  · intro d _ hd
    rw [hM (M + d) (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- Top-degree formula for (5): `(e · s)_M = e_M s₀` when `e` vanishes above `M`. -/
theorem coeff_rightAct_top (s : LeftSkewPowerSeries K α) {e : SkewInversePoly K α β} {M : ℕ}
    (hM : ∀ j, M < j → e.coeff j = 0) :
    (rightAct e s).coeff M = e.coeff M * s.coeff 0 := by
  rw [coeff_rightAct s hM, Finset.sum_eq_single 0]
  · simp
  · intro d _ hd
    rw [hM (M + d) (by omega), zero_mul, AlphaSection.iterate_map_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- `X⁰ · s = X⁰ s₀`: right multiplication of `X⁰` only sees the constant term. -/
theorem rightAct_single_zero (s : LeftSkewPowerSeries K α) (c : K) :
    rightAct (single 0 c : SkewInversePoly K α β) s = single 0 (c * s.coeff 0) := by
  ext m
  rw [coeff_rightAct_single, coeff_single]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · simp [show ¬ m ≤ 0 by omega, show (0 : ℕ) ≠ m by omega]

/-- `s · X⁰ = X⁰ s₀`: left multiplication into `X⁰` only sees the constant term. -/
theorem leftAct_single_zero (s : LeftSkewPowerSeries K α) (c : K) :
    leftAct s (single 0 c : SkewInversePoly K α β) = single 0 (s.coeff 0 * c) := by
  ext m
  rw [coeff_leftAct_single, coeff_single]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · simp [show ¬ m ≤ 0 by omega, show (0 : ℕ) ≠ m by omega]

/-- `X⁻ⁱc · C k = X⁻ⁱ (c k)`. -/
theorem rightAct_single_C (i : ℕ) (c k : K) :
    rightAct (single i c : SkewInversePoly K α β) (LeftSkewPowerSeries.C k) = single i (c * k) := by
  ext m
  rw [coeff_rightAct_single, coeff_single]
  by_cases hm : m ≤ i
  · by_cases hmi : i = m
    · subst hmi; simp
    · simp [hm, hmi, show i - m ≠ 0 by omega]
  · simp [hm, show i ≠ m by omega]

/-- `X⁻¹c · (d X) = X⁰ β(c d)`: Dischinger–Müller (5) on `X⁻¹`. -/
theorem rightAct_single_one_monomial_one (c d : K) :
    rightAct (single 1 c : SkewInversePoly K α β) (LeftSkewPowerSeries.monomial 1 d)
      = single 0 (β (c * d)) := by
  ext m
  rw [coeff_rightAct_single, coeff_single]
  rcases m with _ | _ | m
  · simp
  · simp
  · simp

/-- A finite nonzero family in `E` has a common top index attained by some member. -/
theorem exists_top_family (e : ℕ → SkewInversePoly K α β) (N : ℕ) (hN : ∀ i, N < i → e i = 0)
    (hne : ∃ i, e i ≠ 0) :
    ∃ M, (∀ i j, M < j → (e i).coeff j = 0) ∧ ∃ i, (e i).coeff M ≠ 0 := by
  classical
  have hP : ∃ M, ∀ i j, M < j → (e i).coeff j = 0 := by
    refine ⟨∑ i ∈ Finset.range (N + 1), (e i).bound, fun i j hj => ?_⟩
    by_cases hi : i ≤ N
    · refine coeff_eq_zero_of_bound_lt (lt_of_le_of_lt ?_ hj)
      exact Finset.single_le_sum (f := fun i => (e i).bound) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    · rw [hN i (by omega)]; rfl
  refine ⟨Nat.find hP, Nat.find_spec hP, ?_⟩
  by_contra hc
  push Not at hc
  rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | hpos
  · obtain ⟨i, hi⟩ := hne
    refine hi (SkewInversePoly.ext fun j => ?_)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [← h0]; simpa using hc i
    · simpa using Nat.find_spec hP i j (by omega)
  · refine Nat.find_min hP (show Nat.find hP - 1 < Nat.find hP by omega) fun i j hj => ?_
    rcases (show j = Nat.find hP ∨ Nat.find hP < j by omega) with rfl | hj'
    · exact hc i
    · exact Nat.find_spec hP i j hj'

theorem single_zero_right (i : ℕ) : (single i (0 : K) : SkewInversePoly K α β) = 0 := by
  ext m; simp [coeff_single]

end SkewInversePoly

namespace R_115

open LeftSkewPowerSeries SkewInversePoly

variable (prm : R_115.Param.{u})

instance noZeroDivisors_series : NoZeroDivisors (R_115.Series prm) :=
  LeftSkewPowerSeries.noZeroDivisors (R_115.alpha_injective prm)

/-- The paper's `U = ker β` is nonzero (Dischinger–Müller p. 1224, using `1 < n`). -/
theorem exists_ker_beta : ∃ u : R_115.Coeffs prm, u ≠ 0 ∧ R_115.beta prm u = 0 :=
  AlphaSection.exists_ne_zero_map_eq_zero (R_115.beta_one prm) (R_115.Y_notMem_range_alpha prm)

/-- `β ∘ α = id`. -/
theorem beta_alpha (k : R_115.Coeffs prm) : R_115.beta prm (R_115.alpha prm k) = k :=
  AlphaSection.map_alpha _ (R_115.beta_one prm) k

/-- `fst : R = S ⋉ E → S` as a ring hom. -/
noncomputable def fstHom : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm) →+* R_115.Series prm where
  toFun := TrivSqZeroExt.fst
  map_one' := rfl
  map_mul' := TrivSqZeroExt.fst_mul
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem fstHom_apply (x : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)) :
    fstHom prm x = x.fst := rfl

end R_115

end DartLean
