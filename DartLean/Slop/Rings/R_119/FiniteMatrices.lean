module

public import DartLean.Slop.Rings.R_119.LeftIdeals
public import DartLean.Slop.Endomorphism.MatrixNilpotentCharpoly
public import DartLean.Slop.Rings.R_175.Subsets

@[expose] public section

open scoped LaurentPolynomial

namespace DartLean

/-! # Units, nilpotents, idempotents and zero divisors of `RING_000119`

`R = ℚ⟨x, y⟩/(xy − 1)` contains the finitary matrices `FM = FM_ω(ℚ)` as the span of the matrix
units `E i j = yⁱ(1 − yx)xʲ`, and `R/FM ≅ ℚ[t, t⁻¹]` via `φ = R_119Krull.lhom`.  For each `N`,
`emb N : M_N(ℚ) → R`, `A ↦ ∑ A i j • E i j`, is multiplicative (a non-unital embedding onto the
corner `(1 − yᴺxᴺ) R (1 − yᴺxᴺ)`), and every element of `FM` is `emb N A` for all large `N`.

* **Units.**  If `u` is a unit then `φ u = c·tⁿ`.  The *index* argument shows `n = 0`: e.g. for
  `n > 0` the elements `a = xⁿ u⁻¹`, `b = u yⁿ` lie in `ℚ + FM` and satisfy `ab = 1`; but on
  `ℚ + FM` one-sided inverses are two-sided (it is `ℚ ⊕ M_N(ℚ)` for large `N`), so `ba = 1`, which
  forces `yⁿxⁿ = 1` — false.  Hence `u = c + emb N A` with `c ≠ 0` and `det (c + A) ≠ 0`.
* **Idempotents / nilpotents.**  `φ` lands in a domain, so `φ e ∈ {0, 1}` and `φ n = 0`; the
  idempotents are the finite-rank idempotent matrices and their complements `1 − emb N A`, and
  the nilpotents are exactly the nilpotent finite matrices.
* **Zero divisors.**  `x` is a left zero divisor iff its Toeplitz operator `ρ x` on `ℕ →₀ ℚ` has
  a nonzero kernel vector (a column `∑ vₙ E n 0` is then killed), and a right zero divisor iff
  `ρ (τ x)` does, where `τ` is the involution `x ↔ y` (the transpose).
-/

namespace R_119

open R_119.NF R_119 R_119Krull R_119 LaurentPolynomial

attribute [local instance] R_119.instStarRing119

local notation "xx" => R_119.x
local notation "yy" => R_119.y

/-! ### Comparing elements through the Toeplitz representation -/

theorem ext_rep {z w : R_119}
    (h : ∀ n, R_119.rep z (Finsupp.single n 1) = R_119.rep w (Finsupp.single n 1)) : z = w := by
  refine rep_injective (Finsupp.lhom_ext fun n c => ?_)
  have hs : (Finsupp.single n c : ℕ →₀ ℚ) = c • Finsupp.single n 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, map_smul, h]

theorem E_mul_E (i j k l : ℕ) : E i j * E k l = if j = k then E i l else 0 := by
  refine ext_rep fun n => ?_
  rw [map_mul, mul_apply_eq_comp, rep_E_single]
  by_cases hn : n = l
  · subst hn
    rcases eq_or_ne j k with rfl | hjk
    · simp [rep_E_single]
    · simp [rep_E_single, hjk, hjk.symm]
  · split_ifs <;> simp [hn, rep_E_single]

theorem E_diag_mul_mul_E_diag (i j : ℕ) (z : R_119) :
    E i i * z * E j j = (R_119.rep z (Finsupp.single j 1) i) • E i j := by
  refine ext_rep fun n => ?_
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, rep_E_single, map_smul,
    LinearMap.smul_apply, rep_E_single]
  by_cases hn : n = j
  · subst hn
    rw [ite_eq_left rfl, ite_eq_left rfl, rep_E_diag_apply, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  · rw [ite_eq_right hn, ite_eq_right hn, map_zero, map_zero, smul_zero]

theorem lhom_E (i j : ℕ) : lhom (E i j) = 0 := by
  rw [E, map_mul, map_mul, lhom_e, mul_zero, zero_mul]

/-! ### The embeddings `M_N(ℚ) → R_119` -/

/-- `A ↦ ∑ A i j • E i j`: the `N × N` matrices inside the finitary matrices. -/
noncomputable def emb (N : ℕ) : Matrix (Fin N) (Fin N) ℚ →ₗ[ℚ] R_119 where
  toFun A := ∑ i : Fin N, ∑ j : Fin N, A i j • E i j
  map_add' A B := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c A := by simp [Finset.smul_sum, smul_smul]

theorem emb_apply (N : ℕ) (A : Matrix (Fin N) (Fin N) ℚ) :
    emb N A = ∑ i : Fin N, ∑ j : Fin N, A i j • E i j := rfl

theorem emb_mul (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℚ) :
    emb N (A * B) = emb N A * emb N B := by
  have h : ∀ i j k l : Fin N, (A i j • E i j) * (B k l • E k l)
      = if j = k then (A i j * B j l) • E i l else 0 := by
    intro i j k l
    rw [smul_mul_smul_comm, E_mul_E]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [ite_eq_right (fun h => hjk (Fin.ext h)), ite_eq_right hjk, smul_zero]
  simp only [emb_apply, Finset.sum_mul, Finset.mul_sum, h, Matrix.mul_apply, Finset.sum_smul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, l]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem emb_pow_succ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℚ) (k : ℕ) :
    emb N (A ^ (k + 1)) = emb N A ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, emb_mul, ih, ← pow_succ]

theorem emb_one_eq_sum (N : ℕ) : emb N 1 = ∑ i : Fin N, E i i := by
  simp [emb_apply, Matrix.one_apply, ite_smul]

theorem emb_one (N : ℕ) : emb N 1 = 1 - yy ^ N * xx ^ N := by
  rw [emb_one_eq_sum, Fin.sum_univ_eq_sum_range (fun i => E i i) N]
  simp_rw [E_eq_mon_sub]
  rw [Finset.sum_range_sub' (fun i => mon (i, i))]
  simp [mon]

theorem lhom_emb (N : ℕ) (A : Matrix (Fin N) (Fin N) ℚ) : lhom (emb N A) = 0 := by
  simp [emb_apply, map_sum, map_smul, lhom_E]

theorem emb_mul_y_pow (N : ℕ) (A : Matrix (Fin N) (Fin N) ℚ) : emb N A * yy ^ N = 0 := by
  rw [emb_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_mul_assoc, mul_y_pow_mono (E_mul_y_pow i j) (by omega), smul_zero]

theorem rep_emb_single (N : ℕ) (A : Matrix (Fin N) (Fin N) ℚ) (j : Fin N) :
    R_119.rep (emb N A) (Finsupp.single (j : ℕ) 1) =
      ∑ i : Fin N, A i j • Finsupp.single (i : ℕ) (1 : ℚ) := by
  rw [emb_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
  · rw [map_smul, LinearMap.smul_apply, rep_E_single, ite_eq_left rfl]
  · intro k _ hk
    rw [map_smul, LinearMap.smul_apply, rep_E_single,
      ite_eq_right (fun h => hk (Fin.ext h.symm)), smul_zero]
  · simp

theorem rep_emb_single_apply (N : ℕ) (A : Matrix (Fin N) (Fin N) ℚ) (i j : Fin N) :
    R_119.rep (emb N A) (Finsupp.single (j : ℕ) 1) i = A i j := by
  rw [rep_emb_single, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    rw [Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right (fun h => hk (Fin.ext h)),
      smul_zero]
  · simp

theorem emb_injective (N : ℕ) : Function.Injective (emb N) := by
  intro A B h
  ext i j
  have := congrArg (fun z => R_119.rep z (Finsupp.single (j : ℕ) 1) i) h
  simpa only [rep_emb_single_apply] using this

/-! ### `ℚ + FM` -/

theorem x_pow_mul_mono {f : R_119} {N M : ℕ} (h : xx ^ N * f = 0) (hNM : N ≤ M) :
    xx ^ M * f = 0 := by
  rw [← Nat.sub_add_cancel hNM, pow_add, mul_assoc, h, mul_zero]

/-- A finitary matrix killed by `yᴺ` on the right and `xᴺ` on the left is an `N × N` matrix. -/
theorem eq_emb_of_bound {z : R_119} {N : ℕ} (h1 : z * yy ^ N = 0) (h2 : xx ^ N * z = 0) :
    z = emb N (Matrix.of fun i j : Fin N => R_119.rep z (Finsupp.single (j : ℕ) 1) i) := by
  have hz : z = emb N 1 * z * emb N 1 := by
    rw [emb_one, sub_mul, one_mul, mul_assoc (yy ^ N), h2, mul_zero, sub_zero, mul_sub, mul_one,
      ← mul_assoc, h1, zero_mul, sub_zero]
  conv_lhs => rw [hz]
  rw [emb_one_eq_sum, Finset.sum_mul, Finset.sum_mul, emb_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [E_diag_mul_mul_E_diag]
  rfl

theorem exists_emb_of_mem_FM {z : R_119} (hz : z ∈ FM) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ A : Matrix (Fin N) (Fin N) ℚ, z = emb N A := by
  obtain ⟨N₁, h1⟩ := exists_mul_y_pow_eq_zero hz
  obtain ⟨N₂, h2⟩ := exists_x_pow_mul_eq_zero hz
  refine ⟨max N₁ N₂, fun N hN => ⟨_, eq_emb_of_bound (mul_y_pow_mono h1 (le_of_max_le_left hN))
    (x_pow_mul_mono h2 (le_of_max_le_right hN))⟩⟩

theorem sub_algebraMap_mem_FM {z : R_119} {c : ℚ} (h : lhom z = C c) :
    z - algebraMap ℚ R_119 c ∈ FM := by
  refine mem_FM_of_lhom_eq_zero ?_
  rw [map_sub, AlgHom.commutes, h, C_eq_algebraMap, sub_self]

/-- Every `z` with `φ z = c` is `c + emb N A` for all large `N`. -/
theorem exists_decomp {z : R_119} {c : ℚ} (h : lhom z = C c) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ A : Matrix (Fin N) (Fin N) ℚ,
      z = algebraMap ℚ R_119 c + emb N A := by
  obtain ⟨N₀, hN₀⟩ := exists_emb_of_mem_FM (sub_algebraMap_mem_FM h)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨A, hA⟩ := hN₀ N hN
  exact ⟨A, by rw [← hA]; abel⟩

theorem algebraMap_eq_zero_of_eq_emb {c : ℚ} {N : ℕ} {A : Matrix (Fin N) (Fin N) ℚ}
    (h : algebraMap ℚ R_119 c = emb N A) : c = 0 := by
  have h1 : algebraMap ℚ R_119 c * yy ^ N = 0 := by rw [h, emb_mul_y_pow]
  have h2 : algebraMap ℚ R_119 c = 0 := by
    have := congrArg (xx ^ N * ·) h1
    simp only [mul_zero] at this
    rwa [← mul_assoc, ← Algebra.commutes, mul_assoc, x_pow_mul_y_pow, mul_one] at this
  exact (algebraMap ℚ R_119).injective (by rw [h2, map_zero])

theorem decomp_unique {a b : ℚ} {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℚ}
    (h : algebraMap ℚ R_119 a + emb N A = algebraMap ℚ R_119 b + emb N B) : a = b ∧ A = B := by
  have h1 : algebraMap ℚ R_119 (a - b) = emb N (B - A) := by
    rw [map_sub, map_sub]
    linear_combination (norm := abel_nf) h
  have hab : a = b := sub_eq_zero.mp (algebraMap_eq_zero_of_eq_emb h1)
  subst hab
  exact ⟨rfl, emb_injective N (add_left_cancel h)⟩

theorem mul_decomp (a b : ℚ) (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℚ) :
    (algebraMap ℚ R_119 a + emb N A) * (algebraMap ℚ R_119 b + emb N B) =
      algebraMap ℚ R_119 (a * b) + emb N (a • B + b • A + A * B) := by
  rw [map_add, map_add, map_smul, map_smul, emb_mul, map_mul, Algebra.smul_def,
    Algebra.smul_def, add_mul, mul_add, mul_add, Algebra.commutes b (emb N A)]
  abel

theorem mat_expand {N : ℕ} (a b : ℚ) (A B : Matrix (Fin N) (Fin N) ℚ) :
    (a • 1 + A) * (b • 1 + B) = (a * b) • (1 : Matrix (Fin N) (Fin N) ℚ) + (a • B + b • A + A * B) := by
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, one_mul, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one]
  abel

theorem one_eq_decomp (N : ℕ) : (1 : R_119) = algebraMap ℚ R_119 1 + emb N 0 := by
  rw [map_one, map_zero, add_zero]

/-- **On `ℚ + FM`, one-sided inverses are two-sided**: in the picture `ℚ ⊕ M_N(ℚ)` this is
`Matrix.mul_eq_one_comm`. -/
theorem decomp_mul_comm {a b : ℚ} {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℚ}
    (h : (algebraMap ℚ R_119 a + emb N A) * (algebraMap ℚ R_119 b + emb N B) = 1) :
    (algebraMap ℚ R_119 b + emb N B) * (algebraMap ℚ R_119 a + emb N A) = 1 := by
  rw [mul_decomp, one_eq_decomp N] at h
  obtain ⟨hab, hAB⟩ := decomp_unique h
  have hM : (a • 1 + A) * (b • 1 + B) = 1 := by rw [mat_expand, hab, one_smul, hAB, add_zero]
  have hM' := mul_eq_one_comm.mp hM
  rw [mat_expand, mul_comm b a, hab, one_smul] at hM'
  have hX := add_left_cancel (hM'.trans (add_zero _).symm)
  rw [mul_decomp, one_eq_decomp N, mul_comm b a, hab, hX]

/-- The same, for any two elements with constant image in `ℚ[t, t⁻¹]`. -/
theorem mul_comm_of_lhom_const {u v : R_119} {a b : ℚ} (hu : lhom u = C a) (hv : lhom v = C b)
    (h : u * v = 1) : v * u = 1 := by
  obtain ⟨N₁, h₁⟩ := exists_decomp hu
  obtain ⟨N₂, h₂⟩ := exists_decomp hv
  obtain ⟨A, hA⟩ := h₁ (max N₁ N₂) (le_max_left _ _)
  obtain ⟨B, hB⟩ := h₂ (max N₁ N₂) (le_max_right _ _)
  rw [hA, hB] at h ⊢
  exact decomp_mul_comm h

/-! ### The index argument -/

theorem y_pow_mul_x_pow_ne_one {k : ℕ} (hk : k ≠ 0) : yy ^ k * xx ^ k ≠ 1 := by
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h1 : yy * (yy ^ m * xx ^ (m + 1)) = 1 := by rw [← mul_assoc, ← pow_succ', h]
  have h2 : xx = yy ^ m * xx ^ (m + 1) := by
    calc xx = xx * (yy * (yy ^ m * xx ^ (m + 1))) := by rw [h1, mul_one]
      _ = yy ^ m * xx ^ (m + 1) := by rw [← mul_assoc, R_119.x_mul_y, one_mul]
  exact R_119.y_mul_x_ne_one (by rw [h2]; exact h1)

theorem lhom_y_pow (k : ℕ) : lhom (yy ^ k) = T (-(k : ℤ)) := by
  rw [map_pow, lhom_y, T_pow]; congr 1; ring

theorem T_mul_T_neg (k : ℤ) : (T k : ℚ[T;T⁻¹]) * T (-k) = 1 := by
  rw [← T_add, add_neg_cancel, T_zero]

/-- A unit of `R_119` has constant image in `ℚ[t, t⁻¹]`: `φ u = c·tⁿ` with `n ≠ 0` would make
`xⁿ u⁻¹, u yⁿ` (or `xⁿ u, u⁻¹ yⁿ`) a one-sided-only inverse pair inside `ℚ + FM`. -/
theorem lhom_unit_const {u v : R_119} (huv : u * v = 1) (hvu : v * u = 1) :
    ∃ c : ℚ, c ≠ 0 ∧ lhom u = C c ∧ lhom v = C c⁻¹ := by
  have hU : IsUnit (lhom u) := IsUnit.of_mul_eq_one (lhom v) (by rw [← map_mul, huv, map_one])
  obtain ⟨n, c, hc, hn⟩ := (R_175_mem_units_iff (lhom u)).mp hU
  have hv : lhom v = C c⁻¹ * T (-n) := by
    have h1 : lhom u * lhom v = 1 := by rw [← map_mul, huv, map_one]
    have h2 : (C c * T n) * (C c⁻¹ * T (-n)) = (1 : ℚ[T;T⁻¹]) := by
      rw [show (C c * T n) * (C c⁻¹ * T (-n)) = C (c * c⁻¹) * (T n * T (-n)) by
        rw [map_mul]; ring, mul_inv_cancel₀ hc, map_one, T_mul_T_neg, one_mul]
    rw [hn] at h1
    linear_combination (C c⁻¹ * T (-n)) * h1 - lhom v * h2
  refine ⟨c, hc, ?_⟩
  suffices hn0 : n = 0 by
    subst hn0; simp [hn, hv]
  by_contra hn0
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℕ, k ≠ 0 ∧ (n = k ∨ n = -k) :=
    ⟨n.natAbs, by omega, by omega⟩
  apply y_pow_mul_x_pow_ne_one hk
  rcases hk' with rfl | rfl
  · -- `a = xᵏ v`, `b = u yᵏ`
    have ha : lhom (xx ^ k * v) = C c⁻¹ := by
      rw [map_mul, lhom_x_pow, hv]
      linear_combination (C c⁻¹) * T_mul_T_neg (k : ℤ)
    have hb : lhom (u * yy ^ k) = C c := by
      rw [map_mul, lhom_y_pow, hn]
      linear_combination (C c) * T_mul_T_neg (k : ℤ)
    have hab : (xx ^ k * v) * (u * yy ^ k) = 1 := by
      rw [mul_assoc, ← mul_assoc v, hvu, one_mul, x_pow_mul_y_pow]
    have hba := mul_comm_of_lhom_const ha hb hab
    calc yy ^ k * xx ^ k = (v * u) * (yy ^ k * xx ^ k) * (v * u) := by rw [hvu, one_mul, mul_one]
      _ = v * ((u * yy ^ k) * (xx ^ k * v)) * u := by simp only [mul_assoc]
      _ = 1 := by rw [hba, mul_one, hvu]
  · -- `a = xᵏ u`, `b = v yᵏ`
    have ha : lhom (xx ^ k * u) = C c := by
      rw [map_mul, lhom_x_pow, hn]
      linear_combination (C c) * T_mul_T_neg (k : ℤ)
    have hb : lhom (v * yy ^ k) = C c⁻¹ := by
      rw [map_mul, lhom_y_pow, hv, neg_neg]
      linear_combination (C c⁻¹) * T_mul_T_neg (k : ℤ)
    have hab : (xx ^ k * u) * (v * yy ^ k) = 1 := by
      rw [mul_assoc, ← mul_assoc u, huv, one_mul, x_pow_mul_y_pow]
    have hba := mul_comm_of_lhom_const ha hb hab
    calc yy ^ k * xx ^ k = (u * v) * (yy ^ k * xx ^ k) * (u * v) := by rw [huv, one_mul, mul_one]
      _ = u * ((v * yy ^ k) * (xx ^ k * u)) * v := by simp only [mul_assoc]
      _ = 1 := by rw [hba, mul_one, huv]

/-! ### Zero divisors -/

/-- The involution `τ : x ↔ y` of `RING_000119` (`PROP_000163`), an anti-automorphism; in the
Toeplitz picture it is the transpose (`rep_tau_single_apply`). -/
noncomputable def tau (z : R_119) : R_119 := star z

theorem star_smul_rat (c : ℚ) (z : R_119) : star (c • z) = c • star z := by
  have hs : star (algebraMap ℚ R_119 c) = algebraMap ℚ R_119 c := by
    let f : ℚ →+* R_119 :=
      { toFun := fun q => star (algebraMap ℚ R_119 q)
        map_one' := by rw [map_one, star_one]
        map_mul' := fun a b => by
          rw [← star_mul, ← map_mul, mul_comm]
        map_zero' := by rw [map_zero, star_zero]
        map_add' := fun a b => by rw [map_add, star_add] }
    exact congrArg (fun g : ℚ →+* R_119 => g c) (Subsingleton.elim f (algebraMap ℚ R_119))
  rw [Algebra.smul_def, Algebra.smul_def, star_mul, hs]
  exact (Algebra.commutes c (star z)).symm

/-- `τ` is the transpose of the Toeplitz matrix. -/
theorem rep_tau_single_apply (z : R_119) (i j : ℕ) :
    R_119.rep (tau z) (Finsupp.single j 1) i = R_119.rep z (Finsupp.single i 1) j := by
  have h := congrArg star (E_diag_mul_mul_E_diag j i z)
  rw [star_mul, star_mul, star_E, star_E, star_smul_rat, star_E, ← mul_assoc,
    E_diag_mul_mul_E_diag] at h
  exact smul_left_injective ℚ (E_ne_zero i j) h

/-- A column `∑ wₙ E n 0`: its Toeplitz operator sends `e₀ ↦ w` and kills the other `eₖ`. -/
noncomputable def col (w : ℕ →₀ ℚ) : R_119 := ∑ n ∈ w.support, w n • E n 0

theorem rep_col_single (w : ℕ →₀ ℚ) (k : ℕ) :
    R_119.rep (col w) (Finsupp.single k 1) = if k = 0 then w else 0 := by
  rw [col, map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, rep_E_single]
  split_ifs with hk
  · simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finsupp.sum_single w
  · simp

theorem exists_mul_eq_zero_iff (x : R_119) :
    (∃ z, x * z = 0 ∧ z ≠ 0) ↔ ∃ v : ℕ →₀ ℚ, v ≠ 0 ∧ R_119.rep x v = 0 := by
  constructor
  · rintro ⟨z, hxz, hz⟩
    have hr : R_119.rep z ≠ 0 := fun h => hz (rep_injective (h.trans (map_zero _).symm))
    obtain ⟨u, hu⟩ : ∃ u, R_119.rep z u ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hr (LinearMap.ext hcon)
    refine ⟨R_119.rep z u, hu, ?_⟩
    rw [← mul_apply_eq_comp, ← map_mul, hxz, map_zero, LinearMap.zero_apply]
  · rintro ⟨v, hv, hxv⟩
    refine ⟨col v, ext_rep fun k => ?_, fun h => hv ?_⟩
    · rw [map_mul, mul_apply_eq_comp, rep_col_single, map_zero, LinearMap.zero_apply]
      split_ifs
      · exact hxv
      · exact map_zero _
    · have := rep_col_single v 0
      rwa [h, map_zero, LinearMap.zero_apply, ite_eq_left rfl, eq_comm] at this

end R_119

open R_119 R_119Krull LaurentPolynomial

attribute [local instance] R_119.instStarRing119

/-- **DART's `SUBSET_000002` (units) for `RING_000119`.**  A unit of the Toeplitz–Jacobson
algebra is a nonzero scalar plus a finite matrix, `u = c + ∑_{i,j<N} A i j · E i j`, with
`det (c·1 + A) ≠ 0`; conversely all of these are units.  (No `c·tⁿ`, `n ≠ 0`, survives: the
Fredholm index of `yⁿ` is nonzero.) -/
theorem R_119_mem_units_iff (u : R_119) :
    u ∈ units R_119 ↔ ∃ c : ℚ, c ≠ 0 ∧ ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℚ),
      u = algebraMap ℚ R_119 c + emb N A ∧ (c • (1 : Matrix (Fin N) (Fin N) ℚ) + A).det ≠ 0 := by
  constructor
  · rintro ⟨⟨u, v, huv, hvu⟩, rfl⟩
    obtain ⟨c, hc, hu, hv⟩ := lhom_unit_const huv hvu
    obtain ⟨N₁, h₁⟩ := exists_decomp hu
    obtain ⟨N₂, h₂⟩ := exists_decomp hv
    obtain ⟨A, hA⟩ := h₁ (max N₁ N₂) (le_max_left _ _)
    obtain ⟨B, hB⟩ := h₂ (max N₁ N₂) (le_max_right _ _)
    refine ⟨c, hc, max N₁ N₂, A, hA, ?_⟩
    have h := huv
    rw [hA, hB, mul_decomp, one_eq_decomp (max N₁ N₂)] at h
    obtain ⟨-, hAB⟩ := decomp_unique h
    have hM : (c • 1 + A) * (c⁻¹ • 1 + B) = 1 := by
      rw [mat_expand, mul_inv_cancel₀ hc, one_smul, hAB, add_zero]
    have hdet := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact left_ne_zero_of_mul_eq_one hdet
  · rintro ⟨c, hc, N, A, rfl, hdet⟩
    set M := c • (1 : Matrix (Fin N) (Fin N) ℚ) + A
    have hMu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
    set B := M⁻¹ - c⁻¹ • (1 : Matrix (Fin N) (Fin N) ℚ)
    have hM : (c • 1 + A) * (c⁻¹ • 1 + B) = 1 := by
      change M * (c⁻¹ • 1 + (M⁻¹ - c⁻¹ • 1)) = 1
      rw [add_sub_cancel, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hMu)]
    have h1 : (algebraMap ℚ R_119 c + emb N A) * (algebraMap ℚ R_119 c⁻¹ + emb N B) = 1 := by
      rw [mat_expand, mul_inv_cancel₀ hc, one_smul] at hM
      have hX := add_left_cancel (hM.trans (add_zero _).symm)
      rw [mul_decomp, one_eq_decomp N, mul_inv_cancel₀ hc, hX]
    exact ⟨⟨_, _, h1, decomp_mul_comm h1⟩, rfl⟩

/-- `units R_119` as a set (`R_119_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_119_units_eq :
    (units R_119 : Set R_119) =
      {u : R_119 | ∃ c : ℚ, c ≠ 0 ∧ ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℚ), u = algebraMap ℚ R_119
        c + emb N A ∧ (c • (1 : Matrix (Fin N) (Fin N) ℚ) + A).det ≠ 0} :=
  Set.ext fun y => R_119_mem_units_iff (u := y)

/-- **DART's `SUBSET_000004` (idempotents) for `RING_000119`**: the idempotents are the
finite-rank idempotent matrices `emb N A` and their complements `1 − emb N A`. -/
theorem R_119_mem_idempotents_iff (e : R_119) :
    e ∈ idempotents R_119 ↔ ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℚ),
      IsIdempotentElem A ∧ (e = emb N A ∨ e = 1 - emb N A) := by
  constructor
  · intro he
    have hφ : IsIdempotentElem (lhom e) := by
      change lhom e * lhom e = lhom e; rw [← map_mul, he.eq]
    have hφ' : lhom e = C 0 ∨ lhom e = C 1 := by
      rcases (IsIdempotentElem.iff_eq_zero_or_one (G₀ := ℚ[T;T⁻¹])).mp hφ with h | h
      · left; rw [h, map_zero]
      · right; rw [h, map_one]
    rcases hφ' with h | h
    · obtain ⟨N₀, hN₀⟩ := exists_decomp h
      obtain ⟨A, hA⟩ := hN₀ N₀ le_rfl
      have he2 : e * e = e := he.eq
      rw [hA, mul_decomp] at he2
      obtain ⟨-, hAA⟩ := decomp_unique he2
      simp only [zero_smul, zero_add] at hAA
      refine ⟨N₀, A, hAA, Or.inl ?_⟩
      rw [hA, map_zero, zero_add]
    · obtain ⟨N₀, hN₀⟩ := exists_decomp h
      obtain ⟨A, hA⟩ := hN₀ N₀ le_rfl
      have he2 : e * e = e := he.eq
      rw [hA, mul_decomp] at he2
      obtain ⟨-, hAA⟩ := decomp_unique he2
      simp only [one_smul] at hAA
      refine ⟨N₀, -A, ?_, Or.inr ?_⟩
      · change (-A) * (-A) = -A
        rw [neg_mul_neg]
        linear_combination (norm := abel_nf) hAA
      · rw [hA, map_one, map_neg, sub_neg_eq_add]
  · rintro ⟨N, A, hA, rfl | rfl⟩
    · change emb N A * emb N A = emb N A
      rw [← emb_mul, hA.eq]
    · refine IsIdempotentElem.one_sub ?_
      change emb N A * emb N A = emb N A
      rw [← emb_mul, hA.eq]

/-- `idempotents R_119` as a set (`R_119_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_119_idempotents_eq :
    (idempotents R_119 : Set R_119) =
      {e : R_119 | ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℚ), IsIdempotentElem A ∧
        (e = emb N A ∨ e = 1 - emb N A)} :=
  Set.ext fun y => R_119_mem_idempotents_iff (e := y)

/-- **DART's `SUBSET_000003` (nilpotents) for `RING_000119`**: the nilpotent elements are exactly
the images `emb N A` of nilpotent finite matrices. -/
theorem R_119_mem_nilpotents_iff_isNilpotent (z : R_119) :
    z ∈ nilpotents R_119 ↔ ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℚ),
      IsNilpotent A ∧ z = emb N A := by
  constructor
  · rintro ⟨k, hk⟩
    have hφ : lhom z = C 0 := by
      rw [map_zero]
      exact IsNilpotent.eq_zero ⟨k, by rw [← map_pow, hk, map_zero]⟩
    obtain ⟨N₀, hN₀⟩ := exists_decomp hφ
    obtain ⟨A, hA⟩ := hN₀ N₀ le_rfl
    rw [map_zero, zero_add] at hA
    refine ⟨N₀, A, ⟨k, ?_⟩, hA⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := by
      rcases k with _ | m
      · simp at hk
      · exact ⟨m, rfl⟩
    refine emb_injective N₀ ?_
    rw [emb_pow_succ, ← hA, hk, map_zero]
  · rintro ⟨N, A, ⟨k, hk⟩, rfl⟩
    refine ⟨k + 1, ?_⟩
    rw [← emb_pow_succ, pow_succ, hk, zero_mul, map_zero]

/-- The nilpotent elements are exactly the `emb N A` with `A ∈ M_N(ℚ)` of characteristic
polynomial `X ^ N`. -/
theorem R_119_mem_nilpotents_iff (z : R_119) :
    z ∈ nilpotents R_119 ↔ ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℚ),
      A.charpoly = Polynomial.X ^ N ∧ z = emb N A := by
  simp only [R_119_mem_nilpotents_iff_isNilpotent, matrix_isNilpotent_iff_charpoly_eq_X_pow,
    Fintype.card_fin]

/-- `nilpotents R_119` as a set (`R_119_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_119_nilpotents_eq :
    (nilpotents R_119 : Set R_119) =
      {z : R_119 | ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℚ),
        A.charpoly = Polynomial.X ^ N ∧ z = emb N A} :=
  Set.ext fun y => R_119_mem_nilpotents_iff (z := y)

/-- **DART's `SUBSET_000009` (zero divisors) for `RING_000119`**: `z` is a zero divisor iff the
Toeplitz operator `ρ z` on `ℕ →₀ ℚ` (finitely supported sequences; `x` = left shift, `y` = right
shift) or its transpose `ρ (τ z)` has a nonzero kernel vector.  E.g. `x` kills `e₀`, and `y` is a
zero divisor because its transpose `x` does. -/
theorem R_119_mem_zeroDivisors_iff (z : R_119) :
    z ∈ zeroDivisors R_119 ↔
      (∃ v : ℕ →₀ ℚ, v ≠ 0 ∧ R_119.rep z v = 0) ∨
        (∃ v : ℕ →₀ ℚ, v ≠ 0 ∧ R_119.rep (tau z) v = 0) := by
  change z ∉ nonZeroDivisors R_119 ↔ _
  rw [notMem_nonZeroDivisors_iff, ← exists_mul_eq_zero_iff, ← exists_mul_eq_zero_iff]
  refine or_congr (by simp [Set.Nonempty]) ?_
  simp only [Set.Nonempty, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, hw0⟩
    refine ⟨tau w, ?_, fun h => hw0 ?_⟩
    · rw [tau, tau, ← star_mul, hw, star_zero]
    · rw [← star_star w]; change star (tau w) = 0; rw [h, star_zero]
  · rintro ⟨w, hw, hw0⟩
    refine ⟨tau w, ?_, fun h => hw0 ?_⟩
    · have := congrArg star hw
      simp only [tau, star_mul, star_star, star_zero] at this
      exact this
    · rw [← star_star w]; change star (tau w) = 0; rw [h, star_zero]

/-- `zeroDivisors R_119` as a set (`R_119_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_119_zeroDivisors_eq :
    (zeroDivisors R_119 : Set R_119) =
      {z : R_119 | (∃ v : ℕ →₀ ℚ, v ≠ 0 ∧ R_119.rep z v = 0) ∨
        (∃ v : ℕ →₀ ℚ, v ≠ 0 ∧ R_119.rep (tau z) v = 0)} :=
  Set.ext fun y => R_119_mem_zeroDivisors_iff (z := y)

end DartLean
