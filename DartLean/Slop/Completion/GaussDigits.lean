module

public import DartLean.Slop.Divisibility.GaussianApprox

@[expose] public section

namespace DartLean

open GaussApprox

/-! # `(2 − i)`-adic digit expansions in `ℤ[i]`

For a set `d ⊆ ℕ` of "digits", the partial sums `c_k(d) = ∑_{j < k, j ∈ d} πʲ` (`π = 2 − i`) form a
`π`-adically Cauchy sequence; distinct digit sets give sequences that differ by `±πʲ` modulo
`πʲ⁺¹` at the first difference `j`.  Since `Set ℕ` is uncountable and `ℚ(i)` countable, this is a
cheap substitute for an explicit element of `ℤ₅ ∖ ℚ(i)` (used for `RING_000153` /
`RING_000154`). -/

namespace GaussDigits

theorem piC_ne_zero : piC ≠ 0 := by
  intro h
  exact absurd (GaussianInt.toComplex_eq_zero.mp h) (by decide)

/-- `1/(2 − i) ∉ V₁`. -/
theorem inv_piC_notMem_V₁ : piC⁻¹ ∉ V₁ :=
  notMem_gaussLoc prime_piGauss dvd_rfl
    (fun h => prime_piGauss.not_isUnit (isUnit_of_dvd_one h))
    (by rw [GaussianInt.toComplex_one, inv_mul_cancel₀ piC_ne_zero])

/-- `⋂ₖ πᵏ V₁ = 0`. -/
theorem eq_zero_of_forall_mem_pow {z : ℂ} (hz : z ∈ GaussRat)
    (h : ∀ k : ℕ, ∃ t ∈ V₁, z = piC ^ k * t) : z = 0 := by
  by_contra hz0
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_V₁ (inv_mem_GaussRat hz hz0)
  obtain ⟨t, ht, hzt⟩ := h (n + 1)
  apply inv_piC_notMem_V₁
  have ht0 : t ≠ 0 := by rintro rfl; exact hz0 (by rw [hzt, mul_zero])
  have : piC⁻¹ = (piC ^ n * z⁻¹) * t := by
    have hpn : piC ^ n ≠ 0 := pow_ne_zero _ piC_ne_zero
    rw [hzt, mul_inv, pow_succ]
    field_simp [piC_ne_zero]
  rw [this]
  exact V₁.mul_mem hn ht

open scoped Classical in
/-- The partial sums `c_k(d) = ∑_{j < k, j ∈ d} πʲ`. -/
noncomputable def cd (d : Set ℕ) (k : ℕ) : GaussianInt :=
  ∑ j ∈ Finset.range k, if j ∈ d then piGauss ^ j else 0

theorem pow_dvd_cd_sub (d : Set ℕ) {k K : ℕ} (hkK : k ≤ K) : piGauss ^ k ∣ cd d K - cd d k := by
  classical
  rw [cd, cd, ← Finset.sum_range_add_sum_Ico _ hkK, add_sub_cancel_left]
  refine Finset.dvd_sum fun j hj => ?_
  split_ifs
  · exact pow_dvd_pow _ (Finset.mem_Ico.mp hj).1
  · exact dvd_zero _

/-- `c_K(d) − c_k(d) ∈ πᵏ ℤ[i]` for `k ≤ K`, in `ℂ`. -/
theorem cd_sub_eq (d : Set ℕ) {k K : ℕ} (hkK : k ≤ K) :
    ∃ w : GaussianInt, ((cd d K : GaussianInt) : ℂ) - ((cd d k : GaussianInt) : ℂ)
      = piC ^ k * (w : ℂ) := by
  obtain ⟨w, hw⟩ := pow_dvd_cd_sub d hkK
  exact ⟨w, by rw [← GaussianInt.toComplex_sub, hw, GaussianInt.toComplex_mul, map_pow]⟩

/-- Two digit sets that differ give partial sums differing by `±πʲ` at the first difference. -/
theorem exists_cd_sub {d d' : Set ℕ} (hne : d ≠ d') :
    ∃ (j : ℕ) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧
      ((cd d (j + 1) : GaussianInt) : ℂ) - ((cd d' (j + 1) : GaussianInt) : ℂ) = ε * piC ^ j := by
  classical
  have hex : ∃ j, ¬ (j ∈ d ↔ j ∈ d') := by
    by_contra hc
    push Not at hc
    exact hne (Set.ext hc)
  set j := Nat.find hex with hj
  have hjspec : ¬ (j ∈ d ↔ j ∈ d') := Nat.find_spec hex
  have hlt : ∀ i < j, (i ∈ d ↔ i ∈ d') := fun i hi => by
    have := Nat.find_min hex (hj ▸ hi)
    push Not at this
    exact this
  have hagree : cd d j = cd d' j := by
    rw [cd, cd]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_congr (hlt i (Finset.mem_range.mp hi)) rfl rfl]
  have hsplit : cd d (j + 1) - cd d' (j + 1)
      = (if j ∈ d then piGauss ^ j else 0) - (if j ∈ d' then piGauss ^ j else 0) := by
    rw [cd, cd, Finset.sum_range_succ, Finset.sum_range_succ, ← cd, ← cd, hagree]
    ring
  refine ⟨j, ?_⟩
  by_cases h1 : j ∈ d
  · have h2 : j ∉ d' := fun h2 => hjspec ⟨fun _ => h2, fun _ => h1⟩
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [← GaussianInt.toComplex_sub, hsplit]
    simp only [h1, h2, ↓reduceIte, sub_zero, map_pow, one_mul]
  · have h2 : j ∈ d' := by
      by_contra h2
      exact hjspec ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    refine ⟨-1, Or.inr rfl, ?_⟩
    rw [← GaussianInt.toComplex_sub, hsplit]
    simp only [h1, h2, ↓reduceIte, zero_sub, map_neg, map_pow]
    ring

/-- If `ε πʲ ∈ πʲ⁺¹ V₁` with `ε = ±1`, contradiction. -/
theorem not_eps_pow_mem {j : ℕ} {ε t : ℂ} (hε : ε = 1 ∨ ε = -1) (ht : t ∈ V₁)
    (h : ε * piC ^ j = piC ^ (j + 1) * t) : False := by
  apply inv_piC_notMem_V₁
  have hpj : piC ^ j ≠ 0 := pow_ne_zero _ piC_ne_zero
  have key : ε = piC * t := by
    apply mul_right_cancel₀ hpj
    rw [h]; ring
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  have h1 : ε * t * piC = 1 := by rw [mul_assoc, mul_comm t, ← key, hε2]
  rw [← eq_inv_of_mul_eq_one_left h1]
  refine V₁.mul_mem ?_ ht
  rcases hε with rfl | rfl
  · exact V₁.one_mem
  · exact V₁.neg_mem V₁.one_mem

/-- `Set ℕ` does not inject into the countable `ℤ[i] × ℤ[i]` (Cantor). -/
theorem not_injective_gaussPair (F : Set ℕ → GaussianInt × GaussianInt) :
    ¬ Function.Injective F := by
  intro hinj
  have : Countable GaussianInt :=
    Function.Injective.countable (f := fun z : GaussianInt => (z.re, z.im))
      fun z w h => Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (GaussianInt × GaussianInt)
  exact Function.cantor_injective _ (hg.comp hinj)

/-- **`Set ℕ` does not inject into `ℚ(i)`.** -/
theorem not_injective_gaussRat (Q : Set ℕ → ℂ) (hQ : ∀ d, Q d ∈ GaussRat) :
    ¬ Function.Injective Q := by
  intro hinj
  choose a b hb hab using hQ
  refine not_injective_gaussPair (fun d => (a d, b d)) fun d d' h => hinj ?_
  simp only [Prod.mk.injEq] at h
  have hb0 : ((b d : GaussianInt) : ℂ) ≠ 0 := fun h0 =>
    hb d (GaussianInt.toComplex_eq_zero.mp h0)
  have h1 := hab d
  have h2 := hab d'
  rw [← h.1, ← h.2] at h2
  exact mul_right_cancel₀ hb0 (h1.trans h2.symm)

end GaussDigits

end DartLean
