module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Expand

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # A field of characteristic `p` with `[k : kᵖ] = ∞`

DaRT's `RING_000129` needs *a field `k` of characteristic `p > 0` with `[k : kᵖ] = ∞`*, and
`RING_000137` needs *an infinite field extension `K/k` with `Kᵖ ⊆ k`*.  A single witness serves
both: `k = 𝔽₂(t₀, t₁, t₂, …)`, whose subfield of squares `k²` has infinite index, and for which
`K = k`, `k = k²` is an admissible `RING_000137` pair.

Nothing in Mathlib produces such a field (`PerfectField` covers everything finite or of
characteristic zero, and `[k : kᵖ]` is finite for every finitely generated `k`), so the
construction is transcendental: `t₀, t₁, t₂, …` are linearly independent over `k²`.

The polynomial core is `eq_zero_of_sum_pow_mul_X`: in `R[t₀, t₁, …]` of characteristic `p`, if
`∑ⱼ qⱼᵖ·tⱼ = 0` then every `qⱼ` vanishes — read off the coefficient at `p·m + eᵢ`, where the
`j`-th summand can only contribute when `j = i` because its exponents are `≡ eⱼ (mod p)`.
`Mathlib.Algebra.MvPolynomial.Expand` supplies both halves of that: `coeff_expand_of_not_dvd`
and `coeff_expand_smul`, via `map_frobenius_expand : (expand p f).map (frobenius R p) = f ^ p`. -/

section Polynomial

variable {σ R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [ExpChar R p]

omit hp in
/-- In characteristic `p`, `fᵖ` has no coefficient at an exponent with a non-multiple of `p`. -/
theorem coeff_pow_expChar_of_not_dvd (f : MvPolynomial σ R) {m : σ →₀ ℕ} {i : σ}
    (h : ¬ p ∣ m i) : (f ^ p).coeff m = 0 := by
  rw [← map_frobenius_expand p, coeff_map, coeff_expand_of_not_dvd _ h, map_zero]

/-- In characteristic `p`, the coefficient of `fᵖ` at `p·m` is the `p`-th power of that of `f`. -/
theorem coeff_pow_expChar_smul (f : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (f ^ p).coeff (p • m) = f.coeff m ^ p := by
  rw [← map_frobenius_expand p, coeff_map, coeff_expand_smul p hp.out.ne_zero, frobenius_def]

variable [NoZeroDivisors R]

/-- **`t₀, t₁, …` are `p`-independent**, in polynomial form: if `∑ⱼ qⱼᵖ·tⱼ = 0` then every `qⱼ`
vanishes. -/
theorem eq_zero_of_sum_pow_mul_X {s : Finset σ} {q : σ → MvPolynomial σ R}
    (h : ∑ j ∈ s, q j ^ p * X j = 0) {i : σ} (hi : i ∈ s) : q i = 0 := by
  classical
  have hall : ∀ m : σ →₀ ℕ, (q i).coeff m = 0 := by
    intro m
    have hsum : ∑ j ∈ s, (q j ^ p * X j).coeff (p • m + Finsupp.single i 1) = 0 := by
      rw [← MvPolynomial.coeff_sum, h]; simp
    rw [Finset.sum_eq_single i] at hsum
    · rw [coeff_mul_X, coeff_pow_expChar_smul] at hsum
      exact pow_eq_zero_iff hp.out.ne_zero |>.mp hsum
    · intro j _ hji
      rw [coeff_mul_X']
      split_ifs with hmem
      · refine coeff_pow_expChar_of_not_dvd p _ (i := j) ?_
        have hval : (p • m + Finsupp.single i 1 : σ →₀ ℕ) j = p * m j := by
          simp [hji.symm, mul_comm]
        have hsub : (p • m + Finsupp.single i 1 - Finsupp.single j 1 : σ →₀ ℕ) j
            = p * m j - 1 := by
          rw [Finsupp.tsub_apply, hval, Finsupp.single_eq_same]
        rw [hsub]
        intro hdvd
        have hpos : 1 ≤ p * m j := by
          rw [Finsupp.mem_support_iff, hval] at hmem; omega
        have h1 : p ∣ 1 := by
          have := Nat.dvd_sub (dvd_mul_right p (m j)) hdvd
          rwa [show p * m j - (p * m j - 1) = 1 by omega] at this
        exact absurd (Nat.le_of_dvd one_pos h1) (by have := hp.out.two_le; omega)
      · rfl
    · intro hni; exact absurd hi hni
  exact MvPolynomial.ext _ _ fun m => by rw [hall m]; simp

end Polynomial

/-! ### The witness `𝔽₂(t₀, t₁, t₂, …)` -/

/-- `𝔽₂[t₀, t₁, t₂, …]` (in `Type u`, via `ULift (ZMod 2)`). -/
abbrev ImperfectPoly : Type u := MvPolynomial ℕ (ULift.{u} (ZMod 2))

/-- **`𝔽₂(t₀, t₁, t₂, …)`**, a field of characteristic `2` with `[k : k²] = ∞`. -/
abbrev ImperfectField : Type u := FractionRing ImperfectPoly.{u}

/-- `k² ⊆ k`, the subfield of squares. -/
noncomputable abbrev ImperfectSub : Subfield ImperfectField.{u} :=
  (frobenius ImperfectField.{u} 2).fieldRange

/-- `tᵢ ∈ 𝔽₂(t₀, t₁, …)`. -/
noncomputable def imperfectT (i : ℕ) : ImperfectField.{u} :=
  algebraMap ImperfectPoly.{u} ImperfectField.{u} (X i)

/-- **`t₀, t₁, t₂, …` are linearly independent over `k²`.**  Clear the denominators of the
coefficients and apply `eq_zero_of_sum_pow_mul_X`. -/
theorem linearIndependent_imperfectT :
    LinearIndependent ↥ImperfectSub.{u} imperfectT.{u} := by
  classical
  rw [linearIndependent_iff']
  intro t g hg i hi
  choose u hu using fun j : ℕ => RingHom.mem_fieldRange.mp (g j).property
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors ImperfectPoly.{u}) (t.image u)
  have hint : ∀ j ∈ t, ∃ c : ImperfectPoly.{u},
      algebraMap ImperfectPoly.{u} ImperfectField.{u} c = (b : ImperfectPoly.{u}) • u j :=
    fun j hj => hb (u j) (Finset.mem_image_of_mem u hj)
  choose! c hc using hint
  have hbne : algebraMap ImperfectPoly.{u} ImperfectField.{u} (b : ImperfectPoly.{u}) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
  have hpoly : ∑ j ∈ t, c j ^ 2 * X j = 0 := by
    refine IsFractionRing.injective ImperfectPoly.{u} ImperfectField.{u} ?_
    rw [map_sum, map_zero]
    have hmul : ∀ j ∈ t, algebraMap ImperfectPoly.{u} ImperfectField.{u} (c j ^ 2 * X j)
        = algebraMap ImperfectPoly.{u} ImperfectField.{u} (b : ImperfectPoly.{u}) ^ 2
            * ((g j : ImperfectField.{u}) * imperfectT j) := by
      intro j hj
      rw [map_mul, map_pow, hc j hj, Algebra.smul_def, mul_pow, ← hu j, frobenius_def, imperfectT]
      ring
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]
    have hz : ∑ j ∈ t, (g j : ImperfectField.{u}) * imperfectT j = 0 := by
      rw [← hg]
      exact (Finset.sum_congr rfl fun j _ => rfl).symm
    rw [hz, mul_zero]
  have hci : c i = 0 := eq_zero_of_sum_pow_mul_X 2 hpoly hi
  have hui : u i = 0 := by
    have := hc i hi
    rw [hci, map_zero, Algebra.smul_def] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hbne
  refine Subtype.ext ?_
  rw [← hu i, hui, frobenius_def]
  simp

/-- **`[𝔽₂(t₀, t₁, …) : 𝔽₂(t₀, t₁, …)²] = ∞`.** -/
theorem not_finiteDimensional_imperfectField :
    ¬ FiniteDimensional ↥ImperfectSub.{u} ImperfectField.{u} := by
  intro _
  exact Module.Finite.not_linearIndependent_of_infinite _ linearIndependent_imperfectT

end DartLean
