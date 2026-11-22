module

public import DartLean.Slop.Rings.R_148.Coeff

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # Progression-free killing witnesses in `T = R_158`

`exists_witness B`: there is a finite progression-free `W ⊆ ℤ` such that every `j` with
`|j| ≤ B` starts a progression `j, j + d, j + 2d` whose last two terms lie in `W`.  Take
`g(k) = (⌊k/2⌋ − B) + C·2ᵏ` for `k ≤ 4B + 1` and `C = 4B + 4`: then `g(2e) = j + C·4ᵉ` and
`g(2e+1) = j + 2C·4ᵉ` for `j = e − B`, and `W = g([0, 4B+1])` is progression-free because the
values grow like `C·2ᵏ` (if `g(k₁) + g(k₃) = 2 g(k₂)` with `k₁ < k₂ < k₃` then
`C + C·2^{k₃} − 2B ≤ C·2^{k₃} + 2B`, i.e. `C ≤ 4B`).

`mk_mul_monoT_indW_eq_zero`: if every monomial of `f` is non-constant and every variable `p` of
`f` has such a progression `p, p + d, p + 2d` with `p + d, p + 2d ∈ W`, then `f · x^W = 0` in `T`
(every monomial of the product contains a progression). -/

namespace R_148

/-- The exponent vector of `x^W = Π_{u ∈ W} x_u`. -/
noncomputable def indW (W : Finset ℤ) : ℤ →₀ ℕ := ∑ u ∈ W, Finsupp.single u 1

theorem indW_apply (W : Finset ℤ) (z : ℤ) : indW W z = if z ∈ W then 1 else 0 := by
  classical
  rw [indW, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem progFree_indW {W : Finset ℤ} (hW : ProgressionFree (W : Set ℤ)) : ProgFree (indW W) :=
  progFree_of_support (W : Set ℤ) (fun i hi => by
    rw [indW_apply] at hi
    by_contra h
    exact hi (ite_eq_right h)) hW

theorem mapDomain_indW (W : Finset ℤ) (k : ℤ) :
    (indW W).mapDomain (· + k) = indW (W.image (· + k)) := by
  classical
  rw [indW, Finsupp.mapDomain_finsetSum, indW, Finset.sum_image (fun a _ b _ h => by simpa using h)]
  simp only [Finsupp.mapDomain_single]

/-- **The killing lemma.** -/
theorem mk_mul_monoT_indW_eq_zero {f : MvPolynomial ℤ ℚ} (h0 : constantCoeff f = 0)
    {W : Finset ℤ} (hW : ∀ p ∈ f.vars, ∃ d > 0, p + d ∈ W ∧ p + 2 * d ∈ W) :
    R_158.mk f * monoT (indW W) = 0 := by
  classical
  rw [monoT, ← map_mul]
  change Ideal.Quotient.mk _ _ = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_R_158Ideal_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_mul_monomial'] at hm
  split_ifs at hm with hle
  swap
  · exact absurd rfl hm
  rw [mul_one] at hm
  have hm0 : m - indW W ≠ 0 := by
    rintro h
    rw [h, ← constantCoeff_eq] at hm
    exact hm h0
  obtain ⟨p, hp⟩ : ∃ p, (m - indW W) p ≠ 0 := by
    by_contra h
    push Not at h
    exact hm0 (Finsupp.ext h)
  have hpv : p ∈ f.vars :=
    (MvPolynomial.mem_vars_iff_mem_support p).mpr ⟨m - indW W, MvPolynomial.mem_support_iff.mpr hm,
      Finsupp.mem_support_iff.mpr hp⟩
  obtain ⟨d, hd, h1, h2⟩ := hW p hpv
  refine ⟨_, ⟨p, d, hd, rfl⟩, gen_le m p d hd ?_ ?_ ?_⟩
  · rw [Finsupp.tsub_apply] at hp
    omega
  · have := hle (p + d)
    rw [indW_apply, ite_eq_left h1] at this
    omega
  · have := hle (p + 2 * d)
    rw [indW_apply, ite_eq_left h2] at this
    omega

/-- The witness values `g(k) = (⌊k/2⌋ − B) + C·2ᵏ`, `C = 4B + 4`. -/
def wit (B : ℕ) (k : ℕ) : ℤ := ((k : ℤ) / 2 - B) + (4 * B + 4) * 2 ^ k

theorem wit_bounds {B k : ℕ} (hk : k ≤ 4 * B + 1) :
    (4 * B + 4) * 2 ^ k - (B : ℤ) ≤ wit B k ∧ wit B k ≤ (4 * B + 4) * 2 ^ k + (B : ℤ) := by
  unfold wit
  constructor <;> omega

theorem wit_mono {B k k' : ℕ} (h : k ≤ k') : wit B k ≤ wit B k' := by
  unfold wit
  have h1 : (k : ℤ) / 2 ≤ (k' : ℤ) / 2 := Int.ediv_le_ediv (by norm_num) (by exact_mod_cast h)
  have h2 : (2 : ℤ) ^ k ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) h
  have h3 : ((4 * B + 4 : ℤ)) * 2 ^ k ≤ (4 * B + 4) * 2 ^ k' :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

theorem progressionFree_wit (B : ℕ) :
    ProgressionFree ((((Finset.range (4 * B + 2)).image (wit B)) : Finset ℤ) : Set ℤ) := by
  rintro z a ha ⟨h1, h2, h3⟩
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at h1 h2 h3
  obtain ⟨k1, hk1, e1⟩ := h1
  obtain ⟨k2, hk2, e2⟩ := h2
  obtain ⟨k3, hk3, e3⟩ := h3
  have h23 : k2 < k3 := by
    by_contra h
    have := wit_mono (B := B) (not_lt.mp h)
    omega
  have b1 := wit_bounds (B := B) (k := k1) (by omega)
  have b2 := wit_bounds (B := B) (k := k2) (by omega)
  have b3 := wit_bounds (B := B) (k := k3) (by omega)
  have p1 : (1 : ℤ) ≤ 2 ^ k1 := one_le_pow₀ (by norm_num)
  have p23 : (2 : ℤ) ^ (k2 + 1) ≤ 2 ^ k3 := pow_le_pow_right₀ (by norm_num) h23
  rw [pow_succ] at p23
  have hC : (0 : ℤ) ≤ 4 * B + 4 := by positivity
  have q1 : ((4 * B + 4 : ℤ)) * 1 ≤ (4 * B + 4) * 2 ^ k1 := mul_le_mul_of_nonneg_left p1 hC
  have q23 : ((4 * B + 4 : ℤ)) * (2 ^ k2 * 2) ≤ (4 * B + 4) * 2 ^ k3 :=
    mul_le_mul_of_nonneg_left p23 hC
  nlinarith

/-- **Existence of the witness set.** -/
theorem exists_witness (B : ℕ) : ∃ W : Finset ℤ, ProgressionFree (W : Set ℤ) ∧
    ∀ j : ℤ, |j| ≤ B → ∃ d > 0, j + d ∈ W ∧ j + 2 * d ∈ W := by
  refine ⟨(Finset.range (4 * B + 2)).image (wit B), progressionFree_wit B, fun j hj => ?_⟩
  rw [abs_le] at hj
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = j + B := ⟨(j + B).toNat, Int.toNat_of_nonneg (by omega)⟩
  refine ⟨(4 * B + 4) * 2 ^ (2 * e), by positivity, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨2 * e, Finset.mem_range.mpr (by omega), ?_⟩
    unfold wit
    push_cast
    omega
  · refine Finset.mem_image.mpr ⟨2 * e + 1, Finset.mem_range.mpr (by omega), ?_⟩
    unfold wit
    push_cast
    rw [pow_succ]
    have : ((2 * (e : ℤ) + 1) / 2) = e := by omega
    rw [this]
    ring_nf
    omega

end R_148

end DartLean
