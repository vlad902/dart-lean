module

public import DartLean.Slop.Rings.R_94.Def

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # Monomial calculus in `RING_000094 = ℚ[x₁, x₂, …] / (xᵢ², xᵢxⱼ (j ≥ 2i))`

`I_94` is a **monomial** ideal, so a monomial survives in `R_94` exactly when it is divisible by
no generator (`mem_I_94`).  Two reusable consequences are packaged here.

* `mul_monomial_eq_zero` — if every "variable times `d`" is divisible by a generator, then the
  whole maximal ideal annihilates `x^d`.  This is what makes `x₁` (index `0` here) and
  `x₂x₃` (indices `1, 2`) socle elements.
* `coeff_notMem_of_mem_I_94` — an element of `I_94` has zero coefficient at any exponent that no
  generator divides; this is the standard way to certify that two polynomials stay distinct in
  `R_94`. -/

theorem coeff_eq_zero_of_mem_I_94 {f : S_94} (hf : f ∈ I_94) {d : ℕ →₀ ℕ}
    (hd : ¬ ∃ e ∈ T94set, e ≤ d) : f.coeff d = 0 := by
  by_contra h
  exact hd (mem_I_94.mp hf d (mem_support_iff.mpr h))

theorem monomial_ne_zero_of_94 {d : ℕ →₀ ℕ} (hd : ¬ ∃ e ∈ T94set, e ≤ d) :
    π_94 (monomial d 1) ≠ 0 := by
  intro h
  have := coeff_eq_zero_of_mem_I_94 (π_94_eq_zero_iff.mp h) hd
  rw [coeff_monomial, ite_eq_left rfl] at this
  exact one_ne_zero this

/-- **The maximal ideal annihilates `x^d`** as soon as every `xⱼ · x^d` is divisible by a
generator. -/
theorem mul_monomial_eq_zero {z : S_94} (hz : constantCoeff z = 0) {d : ℕ →₀ ℕ}
    (h : ∀ j : ℕ, ∃ e ∈ T94set, e ≤ Finsupp.single j 1 + d) :
    π_94 z * π_94 (monomial d 1) = 0 := by
  classical
  rw [← map_mul, π_94_eq_zero_iff, mem_I_94]
  intro m hm
  obtain ⟨m₀, hm₀, m₁, hm₁, hsum⟩ :=
    Finset.mem_add.mp (support_mul z (monomial d (1 : ℚ)) hm)
  have hm₁d : m₁ = d := by
    by_contra hne
    rw [mem_support_iff, coeff_monomial, ite_eq_right (fun h ↦ hne h.symm)] at hm₁
    exact hm₁ rfl
  have hm₀ne : m₀ ≠ 0 := by
    rintro rfl
    rw [mem_support_iff] at hm₀
    exact hm₀ (by rwa [constantCoeff_eq] at hz)
  obtain ⟨j, hj⟩ : ∃ j, 1 ≤ m₀ j := by
    by_contra hcon
    push Not at hcon
    refine hm₀ne (Finsupp.ext fun k ↦ ?_)
    have hk := hcon k
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  obtain ⟨e, he, hle⟩ := h j
  refine ⟨e, he, hle.trans ?_⟩
  rw [← hsum, hm₁d]
  exact add_le_add (Finsupp.single_le_iff.mpr hj) (le_refl d)

end DartLean
