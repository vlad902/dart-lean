module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.NormalForm

@[expose] public section

namespace DartLean

open Filter Metric Set Topology

/-! # Divisors and vanishing orders of entire functions

Basic API for the ring of entire functions `ℂ → ℂ` (DART's `RING_000037`, see
`DartLean/Slop/Rings/R_37/Def.lean`), phrased for plain functions `ℂ → ℂ` satisfying
`Differentiable ℂ f` rather than for the bundled subring, so that it can be reused freely.

The three facts developed here are the input to a Weierstrass-factorization development and to
the proof that the ring of entire functions is Bézout:

* `DartLean.R_37.analyticOrderAt_ne_top` — a nonzero entire function has *finite* vanishing
  order at every point (identity theorem);
* `DartLean.R_37.finite_zeros_inter_closedBall` — its zero set meets every closed ball in a
  finite set (the zeros are isolated, and a discrete closed subset of a compact set is finite);
* `DartLean.R_37.exists_mul_of_analyticOrderAt_le` — the **division lemma**: if
  `ord_w g ≤ ord_w f` for every `w`, then `g ∣ f` in the ring of entire functions.

The division lemma is where all the work is.  It is *not* proved by hand-rolling removable
singularities; instead `f / g` is handled by Mathlib's meromorphic normal-form machinery
(`toMeromorphicNFOn`): the normal form `h` of `f / g` on `Set.univ` has nonnegative divisor by
hypothesis, hence is analytic (`MeromorphicNFOn.divisor_nonneg_iff_analyticOnNhd`), and it agrees
with `f / g` off a codiscrete set, so `g * h` and `f` are two entire functions agreeing on a set
with accumulation points — the identity theorem finishes.  Note that the last step genuinely needs
the identity theorem: pointwise, `f z = g z * (f z / g z)` fails at the zeros of `g` because of
Lean's `x / 0 = 0` convention.
-/

namespace R_37

variable {f g : ℂ → ℂ}

/-! ### Finiteness of the vanishing order -/

/--
An entire function that is not identically zero has **finite** vanishing order at every point.

This is the identity theorem: `analyticOrderAt f w = ⊤` says exactly that `f` vanishes on a
neighbourhood of `w` (`analyticOrderAt_eq_top`), and on the preconnected set `ℂ` that forces
`f = 0`.
-/
theorem analyticOrderAt_ne_top (hf : Differentiable ℂ f) (hf0 : ∃ z, f z ≠ 0) (w : ℂ) :
    analyticOrderAt f w ≠ ⊤ := by
  intro htop
  rw [AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero w hf.analyticAt] at htop
  obtain ⟨z, hz⟩ := hf0
  exact hz (by rw [htop]; rfl)

/-- The `ℕ`-valued form of `analyticOrderAt_ne_top`: for a nonzero entire function the `ℕ∞`-valued
and the `ℕ`-valued vanishing orders agree. -/
theorem natCast_analyticOrderNatAt (hf : Differentiable ℂ f) (hf0 : ∃ z, f z ≠ 0)
    (w : ℂ) :
    (analyticOrderNatAt f w : ℕ∞) = analyticOrderAt f w :=
  Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top hf hf0 w)

/-- For a nonzero entire function, `analyticOrderNatAt f w = 0` exactly at the non-zeros of `f`. -/
theorem analyticOrderNatAt_eq_zero_iff (hf : Differentiable ℂ f) (hf0 : ∃ z, f z ≠ 0)
    (w : ℂ) :
    analyticOrderNatAt f w = 0 ↔ f w ≠ 0 := by
  rw [← Nat.cast_inj (R := ℕ∞), natCast_analyticOrderNatAt hf hf0, Nat.cast_zero,
    analyticOrderAt_eq_zero]
  simp [hf.analyticAt w]

/-- A point is a zero of a nonzero entire function iff its (`ℕ`-valued) order there is positive. -/
theorem analyticOrderNatAt_pos_iff (hf : Differentiable ℂ f) (hf0 : ∃ z, f z ≠ 0)
    (w : ℂ) :
    0 < analyticOrderNatAt f w ↔ f w = 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, analyticOrderNatAt_eq_zero_iff hf hf0, not_not]

/-! ### Local finiteness of the zero set -/

/--
The zero set of a nonzero entire function meets every closed ball in a **finite** set.

The zeros of `f` are exactly the support of the divisor of `f` on the ball (the order is `0`
precisely off the zero set, and never `⊤` by `analyticOrderAt_ne_top`), and a divisor has finite
support on a compact set.
-/
theorem finite_zeros_inter_closedBall (hf : Differentiable ℂ f) (hf0 : ∃ z, f z ≠ 0)
    (R : ℝ) :
    ({z | f z = 0} ∩ closedBall 0 R).Finite := by
  have hm : MeromorphicOn f (closedBall (0 : ℂ) R) := fun z _ => (hf.analyticAt z).meromorphicAt
  refine ((MeromorphicOn.divisor f (closedBall (0 : ℂ) R)).finiteSupport
    (isCompact_closedBall 0 R)).subset ?_
  rintro z ⟨hz0, hzR⟩
  have h1 : analyticOrderAt f z ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨hf.analyticAt z, hz0⟩
  have h2 : analyticOrderAt f z ≠ ⊤ := analyticOrderAt_ne_top hf hf0 z
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h2
  have hn0 : n ≠ 0 := by rintro rfl; exact h1 hn.symm
  simp [Function.mem_support, MeromorphicOn.divisor_apply hm hzR,
    (hf.analyticAt z).meromorphicOrderAt_eq, ← hn, hn0]

/-- Restatement of `finite_zeros_inter_closedBall`: a nonzero entire function has finitely many
zeros in any bounded set. -/
theorem finite_zeros_of_bounded (hf : Differentiable ℂ f) (hf0 : ∃ z, f z ≠ 0) {s : Set ℂ}
    (hs : Bornology.IsBounded s) : ({z | f z = 0} ∩ s).Finite := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  exact (finite_zeros_inter_closedBall hf hf0 R).subset
    (Set.inter_subset_inter_right _ hR)

/-! ### Orders of products and sums -/

/-- The vanishing order of a product of entire functions is the sum of the vanishing orders.
(A thin wrapper over `analyticOrderAt_mul`.) -/
theorem analyticOrderAt_mul (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (w : ℂ) :
    analyticOrderAt (f * g) w = analyticOrderAt f w + analyticOrderAt g w :=
  _root_.analyticOrderAt_mul (hf.analyticAt w) (hg.analyticAt w)

/-- Multiplying by a nowhere-vanishing entire function does not change the vanishing order. -/
theorem analyticOrderAt_mul_of_ne_zero (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hg0 : ∀ z, g z ≠ 0) (w : ℂ) :
    analyticOrderAt (f * g) w = analyticOrderAt f w := by
  rw [analyticOrderAt_mul hf hg w,
    (analyticOrderAt_eq_zero (f := g) (z₀ := w)).mpr (Or.inr (hg0 w)), add_zero]

/-- The `ℕ`-valued form: the order of a product of nonzero entire functions is the sum of the
orders. -/
theorem analyticOrderNatAt_mul (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf0 : ∃ z, f z ≠ 0) (hg0 : ∃ z, g z ≠ 0) (w : ℂ) :
    analyticOrderNatAt (f * g) w = analyticOrderNatAt f w + analyticOrderNatAt g w :=
  _root_.analyticOrderNatAt_mul (hf.analyticAt w) (hg.analyticAt w)
    (analyticOrderAt_ne_top hf hf0 w) (analyticOrderAt_ne_top hg hg0 w)

/-- The `ℕ`-valued form of `analyticOrderAt_mul_of_ne_zero`. -/
theorem analyticOrderNatAt_mul_of_ne_zero (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hg0 : ∀ z, g z ≠ 0) (w : ℂ) :
    analyticOrderNatAt (f * g) w = analyticOrderNatAt f w := by
  simp [analyticOrderNatAt, analyticOrderAt_mul_of_ne_zero hf hg hg0 w]

/-- The vanishing order of a sum of entire functions is at least the minimum of the two orders.
(A thin wrapper over `le_analyticOrderAt_add`.) -/
theorem le_analyticOrderAt_add_entire (f g : ℂ → ℂ) (w : ℂ) :
    min (analyticOrderAt f w) (analyticOrderAt g w) ≤ analyticOrderAt (f + g) w :=
  le_analyticOrderAt_add

/-- The vanishing order of a difference of entire functions is at least the minimum of the two
orders. -/
theorem le_analyticOrderAt_sub_entire (f g : ℂ → ℂ) (w : ℂ) :
    min (analyticOrderAt f w) (analyticOrderAt g w) ≤ analyticOrderAt (f - g) w :=
  le_analyticOrderAt_sub

/-! ### The identity theorem in the form we need -/

/--
Two entire functions that agree on a set that is codiscrete in `ℂ` agree everywhere.
-/
theorem eq_of_eventuallyEq_codiscrete (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : f =ᶠ[Filter.codiscrete ℂ] g) : f = g := by
  by_contra hne
  obtain ⟨w, hw⟩ : ∃ w, (f - g) w ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hne (funext fun z => sub_eq_zero.mp (h' z))
  -- `f - g` is a nonzero entire function vanishing on a set that is codiscrete, hence with an
  -- accumulation point; that contradicts finiteness of its order.
  have hd : Differentiable ℂ (f - g) := hf.sub hg
  have hd0 : ∃ z, (f - g) z ≠ 0 := ⟨w, hw⟩
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (f - g) z = 0 := by
    have := nhdsNE_le_codiscrete (0 : ℂ) h
    filter_upwards [this] with z hz using sub_eq_zero.mpr hz
  rcases (hd.analyticAt (0 : ℂ)).eventually_eq_zero_or_eventually_ne_zero with hz | hz
  · exact analyticOrderAt_ne_top hd hd0 0 (analyticOrderAt_eq_top.mpr hz)
  · exact (hev.and hz).exists.elim fun _ h => h.2 h.1

/-! ### Division -/

/--
**Division lemma for entire functions.**  If `g` is a nonzero entire function whose vanishing order
is everywhere at most that of the entire function `f`, then `g` divides `f` in the ring of entire
functions: `f = g * h` for an entire `h`.

Together with `analyticOrderAt_ne_top` this is the statement that the divisor map is a divisibility
criterion on the ring of entire functions.
-/
theorem exists_mul_of_analyticOrderAt_le (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hg0 : ∃ z, g z ≠ 0) (hle : ∀ w, analyticOrderAt g w ≤ analyticOrderAt f w) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ f = g * h := by
  have hfa : ∀ z, AnalyticAt ℂ f z := hf.analyticAt
  have hga : ∀ z, AnalyticAt ℂ g z := hg.analyticAt
  have hqm : MeromorphicOn (f / g) Set.univ :=
    fun z _ => (hfa z).meromorphicAt.div (hga z).meromorphicAt
  -- The quotient has nonnegative order everywhere.
  have hord : ∀ z, (0 : WithTop ℤ) ≤ meromorphicOrderAt (f / g) z := by
    intro z
    rw [meromorphicOrderAt_div (hfa z).meromorphicAt (hga z).meromorphicAt,
      (hfa z).meromorphicOrderAt_eq, (hga z).meromorphicOrderAt_eq]
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (analyticOrderAt_ne_top hg hg0 z)
    rcases eq_or_ne (analyticOrderAt f z) ⊤ with hft | hft
    · simp [hft]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hft
      have hmn : m ≤ n := by
        have h := hle z
        rw [← hm, ← hn, Nat.cast_le] at h
        exact h
      rw [← hm, ← hn]
      simp only [ENat.map_natCast]
      exact_mod_cast sub_nonneg.mpr (Int.ofNat_le.mpr hmn)
  -- Its normal form is the function we want.
  have hHd : Differentiable ℂ (toMeromorphicNFOn (f / g) Set.univ) := by
    rw [← Complex.analyticOnNhd_univ_iff_differentiable]
    refine (meromorphicNFOn_toMeromorphicNFOn (f / g)
      Set.univ).divisor_nonneg_iff_analyticOnNhd.mp ?_
    rw [MeromorphicOn.divisor_of_toMeromorphicNFOn hqm,
      Function.locallyFinsuppWithin.le_def, Pi.le_def]
    intro z
    simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
      MeromorphicOn.divisor_apply hqm (Set.mem_univ z), WithTop.untop₀_nonneg]
    exact hord z
  refine ⟨toMeromorphicNFOn (f / g) Set.univ, hHd, ?_⟩
  -- `f = g * H` off a codiscrete set, hence everywhere.
  refine eq_of_eventuallyEq_codiscrete hf (hg.mul hHd) ?_
  have h₁ : (f / g) =ᶠ[Filter.codiscrete ℂ] toMeromorphicNFOn (f / g) Set.univ :=
    toMeromorphicNFOn_eqOn_codiscrete hqm
  have h₂ : g ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℂ :=
    AnalyticOnNhd.preimage_zero_mem_codiscrete
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hg) hg0.choose_spec
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  have hgz : g z ≠ 0 := hz₂
  have hzq : f z / g z = toMeromorphicNFOn (f / g) Set.univ z := hz₁
  rw [Pi.mul_apply, ← hzq, mul_div_cancel₀ _ hgz]

/-- The easy converse of `exists_mul_of_analyticOrderAt_le`: a factor never has larger vanishing
order than the product. -/
theorem analyticOrderAt_le_of_eq_mul {h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) (hfgh : f = g * h) (w : ℂ) :
    analyticOrderAt g w ≤ analyticOrderAt f w := by
  rw [hfgh, analyticOrderAt_mul hg hh w]
  exact le_self_add

/--
**Divisibility in the ring of entire functions is detected by the vanishing orders.**  For `g` a
nonzero entire function, `g` divides the entire function `f` (by an entire quotient) iff `g`
vanishes to order at most that of `f` at every point.
-/
theorem exists_mul_iff_analyticOrderAt_le (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hg0 : ∃ z, g z ≠ 0) :
    (∃ h : ℂ → ℂ, Differentiable ℂ h ∧ f = g * h) ↔
      ∀ w, analyticOrderAt g w ≤ analyticOrderAt f w :=
  ⟨fun ⟨_, hh, hfgh⟩ => analyticOrderAt_le_of_eq_mul hg hh hfgh,
    exists_mul_of_analyticOrderAt_le hf hg hg0⟩

end R_37

end DartLean
