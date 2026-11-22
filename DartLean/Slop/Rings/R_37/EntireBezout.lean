module

public import DartLean.Slop.Rings.R_37.MittagLeffler

@[expose] public section

namespace DartLean

open Filter Metric Set Topology

namespace R_37

/-! # The ring of entire functions is Bézout

Two classical theorems, both due to Helmer (*Divisibility properties of integral functions*,
Duke Math. J. **6** (1940) 345–356; see also Lam, *Exercises in Classical Ring Theory*, 2nd ed.,
Ex. 2.10 / p. 286 and Rudin, *Real and Complex Analysis*, 3rd ed., Thm 15.15):

* `DartLean.R_37.exists_bezout_of_no_common_zero` — **Wedderburn's lemma**: two entire
  functions without a common zero generate the unit ideal;
* `DartLean.R_37.exists_gcd_bezout` — every pair of entire functions has a greatest common
  divisor which is an integral combination of them.

The input is `DartLean.R_37.exists_entire_inv_mod` (`DartLean/Slop/Rings/R_37/MittagLeffler.lean`), the
Mittag-Leffler interpolation theorem, together with the Weierstrass factorization theorem
(`DartLean.exists_entire_of_divisor`) and the divisor-theoretic divisibility criterion
(`DartLean.R_37.exists_mul_of_analyticOrderAt_le`).
-/

/-- **Wedderburn's lemma.**  Two entire functions with no common zero, one of them nonzero,
generate the unit ideal of the ring of entire functions. -/
theorem exists_bezout_of_no_common_zero {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (hF0 : ∃ z, F z ≠ 0) (hcop : ∀ z, F z ≠ 0 ∨ G z ≠ 0) :
    ∃ a b : ℂ → ℂ, Differentiable ℂ a ∧ Differentiable ℂ b ∧
      ∀ z, a z * F z + b z * G z = 1 := by
  obtain ⟨b, hbd, hord⟩ := exists_entire_inv_mod hF hF0 hG
    fun z hz => (hcop z).resolve_left (not_not_intro hz)
  obtain ⟨a, had, hae⟩ := exists_mul_of_analyticOrderAt_le
    (f := fun z => 1 - G z * b z) (g := F) (by fun_prop) hF hF0 hord
  refine ⟨a, b, had, hbd, fun z => ?_⟩
  have h := congrFun hae z
  simp only [Pi.mul_apply] at h
  linear_combination -h

/-- **Greatest common divisors in the ring of entire functions.**  Any two nonzero entire
functions `f`, `g` have a common divisor `d` which is an integral combination `a * f + b * g`
of them (so it is a gcd, and `(f, g) = (d)`).

`d` is the Weierstrass product with divisor `min (ord f) (ord g)`; the cofactors `p`, `q` then
have no common zero, so Wedderburn's lemma applies to them. -/
theorem exists_gcd_bezout {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf0 : ∃ z, f z ≠ 0) (hg0 : ∃ z, g z ≠ 0) :
    ∃ d p q a b : ℂ → ℂ, Differentiable ℂ d ∧ Differentiable ℂ p ∧ Differentiable ℂ q ∧
      Differentiable ℂ a ∧ Differentiable ℂ b ∧
      f = d * p ∧ g = d * q ∧ ∀ z, a z * f z + b z * g z = d z := by
  classical
  have hfnat : ∀ z, ((analyticOrderNatAt f z : ℕ) : ℕ∞) = analyticOrderAt f z :=
    fun z => Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top hf hf0 z)
  have hgnat : ∀ z, ((analyticOrderNatAt g z : ℕ) : ℕ∞) = analyticOrderAt g z :=
    fun z => Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top hg hg0 z)
  set m : ℂ → ℕ := fun z => min (analyticOrderNatAt f z) (analyticOrderNatAt g z) with hm
  have hsupp : Function.support m ⊆ {z | f z = 0} := by
    intro z hz
    by_contra hfz
    have h0 : analyticOrderNatAt f z = 0 := (analyticOrderNatAt_eq_zero_iff hf hf0 z).mpr hfz
    exact hz (by simp [hm, h0])
  have hloc : ∀ R : ℝ, (Function.support m ∩ closedBall 0 R).Finite :=
    fun R => (finite_zeros_inter_closedBall hf hf0 R).subset
      (Set.inter_subset_inter_left _ hsupp)
  obtain ⟨d, hd, hd0, hdord⟩ := exists_entire_of_divisor m hloc
  -- `d` divides both `f` and `g`.
  obtain ⟨p, hp, hfp⟩ := exists_mul_of_analyticOrderAt_le hf hd hd0 (fun z => by
    rw [hdord z, ← hfnat z]
    exact_mod_cast min_le_left _ _)
  obtain ⟨q, hq, hgq⟩ := exists_mul_of_analyticOrderAt_le hg hd hd0 (fun z => by
    rw [hdord z, ← hgnat z]
    exact_mod_cast min_le_right _ _)
  -- The cofactors have no common zero.
  have hcof : ∀ (h r : ℂ → ℂ), Differentiable ℂ h → Differentiable ℂ r → (∃ z, h z ≠ 0) →
      h = d * r → ∀ z, r z = 0 → (m z : ℕ∞) + 1 ≤ analyticOrderAt h z := by
    intro h r hhd hrd hh0 hhr z hrz
    have h1 : (1 : ℕ∞) ≤ analyticOrderAt r z := by
      rw [Order.one_le_iff_ne_zero]
      exact analyticOrderAt_ne_zero.mpr ⟨hrd.analyticAt z, hrz⟩
    rw [hhr, analyticOrderAt_mul hd hrd z, hdord z]
    gcongr
  have hpq : ∀ z, p z ≠ 0 ∨ q z ≠ 0 := by
    intro z
    by_contra hc
    push Not at hc
    have h1 := hcof f p hf hp hf0 hfp z hc.1
    have h2 := hcof g q hg hq hg0 hgq z hc.2
    rw [← hfnat z] at h1
    rw [← hgnat z] at h2
    have h1' : m z + 1 ≤ analyticOrderNatAt f z := by exact_mod_cast h1
    have h2' : m z + 1 ≤ analyticOrderNatAt g z := by exact_mod_cast h2
    simp only [hm] at h1' h2'
    omega
  have hp0 : ∃ z, p z ≠ 0 := by
    obtain ⟨z, hz⟩ := hf0
    refine ⟨z, fun hpz => hz ?_⟩
    have h := congrFun hfp z
    rw [Pi.mul_apply, hpz, mul_zero] at h
    exact h
  obtain ⟨a, b, had, hbd, hab⟩ := exists_bezout_of_no_common_zero hp hq hp0 hpq
  refine ⟨d, p, q, a, b, hd, hp, hq, had, hbd, hfp, hgq, fun z => ?_⟩
  have hfz := congrFun hfp z
  have hgz := congrFun hgq z
  simp only [Pi.mul_apply] at hfz hgz
  rw [hfz, hgz]
  linear_combination d z * hab z

end R_37

end DartLean
