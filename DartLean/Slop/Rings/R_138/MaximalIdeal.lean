module

public import DartLean.Slop.Rings.R_138.Construction
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

/-! # `RING_000138`: Nishimura's Lemma 1.3 — `M = (z₁,z₂,z₃)B` is maximal

Jun-ichi Nishimura, *A few examples of local rings, I*, Kyoto J. Math. **52** (2012) 51–87,
Lemma 1.3 (whose content is (1.3.0), `M ≠ B`).  The construction lives in `Construction.lean`.

## The proof, and how it differs from Nishimura's

Both halves are as in Nishimura:

* `M ≠ B`.  If `1 = Σ βᵢ zᵢ` with `βᵢ ∈ B = ⋃_k R[α_0,…,α_k]`, pick `k` with all `βᵢ ∈ B_k`.
  Every element of `B_k` has the **denominator normal form** `q_k^ν s x = q_k^ν r + G_{k+1} w`
  with `s ∉ N` (`Ck_138`; the chain `α_j ∈ R[α_{j+1}]`, i.e. `alpha_138_chain`, is what makes
  `B_k ⊆ C_k` work for every `j ≤ k`).  Feeding `1 = Σ βᵢ zᵢ` through that form and tracking
  that the `R`-part of a `zᵢ`-multiple lies in `N` (`Jk_138`) produces
  `q_k^ν · s' = G_{k+1} · a` with `s' ∉ N` — which `key_138` refutes.
* `M` maximal.  Every `α_k` lies in `M` (`alpha_mem_Mset_138`, from
  `α_k = q_k p_{k+1}^{k+2}(α_{k+1} − t_k)` and `q_k ∈ N`), so `B = R + M`
  (`exists_rsub_of_mem_Bsub_138`) and `B/M` is a quotient of the field `R/𝔫`, hence a field.

The **one real difference** is `key_138`, i.e. "`G_{k+1} = z_{1(k+1)} z_{2(k+1)}` does not
divide any power of `q_{k+1}` in `R = S_N`".  Nishimura gets this from his Lemma 1.1, an
induction on `k` with regular sequences showing that `(z_{1k}, z_{2k})S_k` is prime.  Here it is
instead reduced to a **coprimality statement about `S` alone**:

> `no_common_prime_138`: no prime `π` of `S` divides both `q_{k+1}` and `G_{k+1}`.

which is proved by a direct induction on `k` whose only tools are (i) a prime dividing
`q_{k+1} = p₁⋯p_{k+1}` divides some `p_h`, hence — by Heitmann's numbering condition
`p_h ∈ S_{h-2}` — involves none of the variables `a_{i,k}` (`mem_Sk_of_prime_dvd_q_138`), and
(ii) such a `π` is therefore fixed by the substitutions `a_{1k} ↦ c`, `a_{2k} ↦ d`
(`Sub_138`), so `π` divides `(z_{1k} + c q_k^{k+1})(z_{2k} + d q_k^{k+1})` for every
`c, d ∈ ℚ`; taking `(c,d) = (0,0), (1,0), (0,1), (1,1)` and the combination
`(1,1) − (1,0) − (0,1) + (0,0)` yields `π ∣ q_k^{2(k+1)}` and `π ∣ G_k`, which is the inductive hypothesis one level down.
The base case is `q_0 = z₁+z₂+z₃`, `G_0 = z₁z₂`, settled by a `totalDegree` argument and
the substitution `z₃ ↦ −z₁−z₂`.

This route needs neither regular sequences, nor Gauss's lemma, nor the saturation statement
`ker Ψ_k ⊆ N`.
-/

open MvPolynomial

/-- In a polynomial ring over a domain a divisor of `g` involves no variable that `g` does not. -/
theorem MvPolynomial.vars_subset_of_dvd {σ K : Type*} [CommRing K] [IsDomain K]
    {f g : MvPolynomial σ K} (hg : g ≠ 0) (h : f ∣ g) : f.vars ⊆ g.vars := by
  obtain ⟨c, rfl⟩ := h
  have hf : f ≠ 0 := by rintro rfl; simp at hg
  have hc : c ≠ 0 := by rintro rfl; simp at hg
  intro v hv
  rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
  rw [degreeOf_mul_eq hf hc]
  omega

namespace DartLean

/-! ## Nishimura's Lemma 1.3: `M = (z₁,z₂,z₃)B` is a maximal ideal of `B` -/

/-- `G_k = z_{1k} z_{2k}`; `G_138 (k+1)` is the numerator of `alpha_138 k`. -/
noncomputable def G_138 (k : ℕ) : S_138 := F_138 (zz_138 0 k) (zz_138 1 k)

theorem G_138_zero : G_138 0 = za_138 0 * za_138 1 := by
  simp [G_138, F_138]

theorem mem_Sk_of_dvd_138 {k : ℕ} {f g : S_138} (hg : g ≠ 0) (hgk : g ∈ Sk_138 k) (h : f ∣ g) :
    f ∈ Sk_138 k :=
  (mem_supported ..).2 <| (Finset.coe_subset.2 (MvPolynomial.vars_subset_of_dvd hg h)).trans
    ((mem_supported ..).1 hgk)

/-- Substituting `a_{1(k+1)} ↦ c`, `a_{2(k+1)} ↦ d` (rational constants) and fixing every other
variable of `S`. -/
noncomputable def subVar_138 (k : ℕ) (c d : ℚ) : Var_138 → S_138
  | Sum.inl (i, j) =>
      if j = k then (if i = 0 then C c else if i = 1 then C d else X (Sum.inl (i, j)))
      else X (Sum.inl (i, j))
  | Sum.inr i => X (Sum.inr i)

/-- The substitution homomorphism `S → S` of `subVar_138`. -/
noncomputable def Sub_138 (k : ℕ) (c d : ℚ) : S_138 →ₐ[ℚ] S_138 := aeval (subVar_138 k c d)

@[simp] theorem Sub_138_aa_zero (k : ℕ) (c d : ℚ) : Sub_138 k c d (aa_138 0 k) = C c := by
  simp [Sub_138, aa_138, subVar_138]

@[simp] theorem Sub_138_aa_one (k : ℕ) (c d : ℚ) : Sub_138 k c d (aa_138 1 k) = C d := by
  simp [Sub_138, aa_138, subVar_138]

/-- The substitution fixes everything in `S_k`. -/
theorem Sub_138_of_mem_Sk {k : ℕ} (c d : ℚ) {g : S_138} (hg : g ∈ Sk_138 k) :
    Sub_138 k c d g = g := by
  have hvars : (↑g.vars : Set Var_138) ⊆ Vars_138 k := (mem_supported ..).1 hg
  have h1 : Sub_138 k c d g = eval₂ (algebraMap ℚ S_138) (X : Var_138 → S_138) g := by
    rw [Sub_138, aeval_def]
    refine eval₂_congr (f := (algebraMap ℚ S_138)) (p := g) (g₁ := subVar_138 k c d)
      (g₂ := (X : Var_138 → S_138)) ?_
    intro v e he hcoeff
    have hv : v ∈ g.vars := (mem_vars_iff_mem_support (p := g) v).2 ⟨e, by simpa using hcoeff, he⟩
    have hv' : v ∈ Vars_138 k := hvars hv
    match v with
    | Sum.inr i => rfl
    | Sum.inl (i, j) =>
        have hj : j < k := hv' (i, j) rfl
        simp only [subVar_138, ite_eq_right (Nat.ne_of_lt hj)]
  rw [h1, ← aeval_def]
  exact aeval_X_left_apply g

/-! ### `q_{k+1}` and `G_{k+1}` have no common prime factor -/

theorem q_138_succ (k : ℕ) : q_138 (k + 1) = q_138 k * p_138 (k + 1) := by
  simp [q_138, Finset.prod_range_succ]

theorem Sub_138_zz_succ_zero (k : ℕ) (c d : ℚ) :
    Sub_138 k c d (zz_138 0 (k + 1)) = zz_138 0 k + C c * q_138 k ^ (k + 1) := by
  rw [zz_138_succ, map_add, map_mul, map_pow, Sub_138_of_mem_Sk _ _ (zz_138_mem_Sk 0 k),
    Sub_138_of_mem_Sk _ _ (q_138_mem_Sk k k le_rfl), Sub_138_aa_zero]

theorem Sub_138_zz_succ_one (k : ℕ) (c d : ℚ) :
    Sub_138 k c d (zz_138 1 (k + 1)) = zz_138 1 k + C d * q_138 k ^ (k + 1) := by
  rw [zz_138_succ, map_add, map_mul, map_pow, Sub_138_of_mem_Sk _ _ (zz_138_mem_Sk 1 k),
    Sub_138_of_mem_Sk _ _ (q_138_mem_Sk k k le_rfl), Sub_138_aa_one]

theorem Sub_138_G_succ (k : ℕ) (c d : ℚ) :
    Sub_138 k c d (G_138 (k + 1)) =
      (zz_138 0 k + C c * q_138 k ^ (k + 1)) * (zz_138 1 k + C d * q_138 k ^ (k + 1)) := by
  rw [G_138, F_138, map_mul, Sub_138_zz_succ_zero, Sub_138_zz_succ_one]

/-- A prime dividing `q_{m}` divides one of `p_0, …, p_m`, all of which lie in `S_{m-1}`. -/
theorem mem_Sk_of_prime_dvd_q_138 {m : ℕ} {π : S_138} (hπ : Prime π) (h : π ∣ q_138 m) :
    π ∈ Sk_138 (m - 1) := by
  rw [q_138] at h
  obtain ⟨j, hj, hdvd⟩ := Prime.exists_mem_finset_dvd hπ h
  have hjm : j < m + 1 := Finset.mem_range.1 hj
  exact mem_Sk_of_dvd_138 (p_138_ne_zero j) (Sk_138_mono (by omega) (p_138_mem_Sk j)) hdvd

theorem dvd_G_of_dvd_G_succ_138 {k : ℕ} {π : S_138} (hSk : π ∈ Sk_138 k)
    (h : π ∣ G_138 (k + 1)) : π ∣ G_138 k := by
  have h0 := map_dvd (Sub_138 k 0 0) h
  rw [Sub_138_of_mem_Sk _ _ hSk, Sub_138_G_succ] at h0
  simpa [G_138, F_138] using h0

theorem dvd_q_of_dvd_G_succ_138 {k : ℕ} {π : S_138} (hπ : Prime π) (hSk : π ∈ Sk_138 k)
    (h : π ∣ G_138 (k + 1)) : π ∣ q_138 k := by
  have h00 := map_dvd (Sub_138 k 0 0) h
  have h10 := map_dvd (Sub_138 k 1 0) h
  have h01 := map_dvd (Sub_138 k 0 1) h
  have h11 := map_dvd (Sub_138 k 1 1) h
  rw [Sub_138_of_mem_Sk _ _ hSk, Sub_138_G_succ] at h00 h10 h01 h11
  set A := zz_138 0 k with hA
  set B := zz_138 1 k with hB
  set Q := q_138 k ^ (k + 1) with hQ
  have hkey : π ∣ (A + C 1 * Q) * (B + C 1 * Q) - (A + C 1 * Q) * (B + C 0 * Q) -
      (A + C 0 * Q) * (B + C 1 * Q) + (A + C 0 * Q) * (B + C 0 * Q) :=
    dvd_add (dvd_sub (dvd_sub h11 h10) h01) h00
  have heq : (A + C 1 * Q) * (B + C 1 * Q) - (A + C 1 * Q) * (B + C 0 * Q) -
      (A + C 0 * Q) * (B + C 1 * Q) + (A + C 0 * Q) * (B + C 0 * Q) = Q ^ 2 := by
    simp only [C_0, C_1]
    ring
  rw [heq] at hkey
  exact Prime.dvd_of_dvd_pow hπ (Prime.dvd_of_dvd_pow hπ hkey)

/-! ### The base case, and the induction -/

theorem p1_138_totalDegree : (p1_138 : S_138).totalDegree = 1 := by
  have hX : ∀ i : Fin 3, (za_138 i : S_138).totalDegree = 1 := fun i => by simp [za_138]
  refine le_antisymm ?_ ?_
  · exact le_trans (totalDegree_add _ _) (max_le (le_trans (totalDegree_add _ _)
      (max_le (le_of_eq (hX 0)) (le_of_eq (hX 1)))) (le_of_eq (hX 2)))
  · have hmem : Finsupp.single (Sum.inr (0 : Fin 3)) 1 ∈ (p1_138 : S_138).support := by
      rw [mem_support_iff]
      simp [p1_138, za_138, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
    simpa using le_totalDegree hmem

theorem G_138_zero_ne_zero : G_138 0 ≠ 0 := by
  rw [G_138_zero]
  exact mul_ne_zero (X_ne_zero _) (X_ne_zero _)

/-- Substituting `z₃ ↦ -z₁ - z₂`, which kills `p₁ = z₁+z₂+z₃` and fixes `z₁z₂`. -/
noncomputable def tau_138 : S_138 →ₐ[ℚ] S_138 :=
  aeval (fun v => if v = Sum.inr (2 : Fin 3) then
    -(X (Sum.inr (0 : Fin 3))) - X (Sum.inr (1 : Fin 3)) else X v)

theorem tau_138_p1 : tau_138 p1_138 = 0 := by
  simp [tau_138, p1_138, za_138]

theorem tau_138_G_zero : tau_138 (G_138 0) = G_138 0 := by
  simp [tau_138, G_138_zero, za_138]

/-- **The key coprimality fact**: no prime of `S` divides both `q_{k+1}` and
`G_{k+1} = z_{1(k+1)} z_{2(k+1)}`. -/
theorem no_common_prime_138 (k : ℕ) {π : S_138} (hπ : Prime π) :
    π ∣ q_138 k → π ∣ G_138 k → False := by
  induction k with
  | zero =>
      intro h1 h2
      have hq0 : q_138 0 = p1_138 := by simp [q_138, p_138_zero]
      rw [hq0] at h1
      obtain ⟨r, hr⟩ := h1
      have hπ0 : π ≠ 0 := hπ.1
      have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact p1_138_ne_zero hr
      have hdeg : π.totalDegree + r.totalDegree = 1 := by
        rw [← totalDegree_mul_of_isDomain hπ0 hr0, ← hr, p1_138_totalDegree]
      have hπdeg : π.totalDegree ≠ 0 := by
        intro hz
        have hC := (totalDegree_eq_zero_iff_eq_C (p := π)).1 hz
        refine hπ.2.1 ?_
        rw [hC]
        exact IsUnit.map (C : ℚ →+* S_138) (isUnit_iff_ne_zero.2 fun hc => hπ0 (by rw [hC, hc, map_zero]))
      have hrdeg : r.totalDegree = 0 := by omega
      have hrC := (totalDegree_eq_zero_iff_eq_C (p := r)).1 hrdeg
      have hb : r.coeff 0 ≠ 0 := fun hc => hr0 (by rw [hrC, hc, map_zero])
      have hrunit : IsUnit r := by
        rw [hrC]; exact IsUnit.map (C : ℚ →+* S_138) (isUnit_iff_ne_zero.2 hb)
      obtain ⟨u, hu⟩ := hrunit.exists_right_inv
      have hdvd : p1_138 ∣ π := ⟨u, by rw [hr, mul_assoc, hu, mul_one]⟩
      obtain ⟨w, hw⟩ := hdvd.trans h2
      have hz := congrArg tau_138 hw
      rw [map_mul, tau_138_p1, zero_mul, tau_138_G_zero] at hz
      exact G_138_zero_ne_zero hz
  | succ k ih =>
      intro h1 h2
      have hSk : π ∈ Sk_138 k := by simpa using mem_Sk_of_prime_dvd_q_138 hπ h1
      exact ih (dvd_q_of_dvd_G_succ_138 hπ hSk h2) (dvd_G_of_dvd_G_succ_138 hSk h2)

/-! ### `G_{k+1}` has a prime factor in `N` which does not divide `q_{k+1}` -/

theorem q_138_mem_N (k : ℕ) : q_138 k ∈ N_138 := by
  induction k with
  | zero => simpa [q_138] using p_138_mem_N 0
  | succ k ih => rw [q_138_succ]; exact Ideal.mul_mem_right _ _ ih

theorem zz_138_mem_N (i : Fin 3) (k : ℕ) : zz_138 i k ∈ N_138 := by
  rw [zz_138]
  exact Ideal.add_mem _ (za_138_mem_N i) (Ideal.sum_mem _ fun j _ =>
    Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (q_138_mem_N j) _ (by omega)))

theorem G_138_mem_N (k : ℕ) : G_138 k ∈ N_138 := by
  rw [G_138, F_138]
  exact Ideal.mul_mem_right _ _ (zz_138_mem_N 0 k)

theorem G_138_succ_ne_zero (k : ℕ) : G_138 (k + 1) ≠ 0 := by
  intro h
  have e : ∀ c d : ℚ, (zz_138 0 k + C c * q_138 k ^ (k + 1)) *
      (zz_138 1 k + C d * q_138 k ^ (k + 1)) = 0 := by
    intro c d; rw [← Sub_138_G_succ, h, map_zero]
  have h00 := e 0 0
  have h10 := e 1 0
  have h01 := e 0 1
  have h11 := e 1 1
  simp only [C_0, C_1] at h00 h10 h01 h11
  have hQ : (q_138 k ^ (k + 1)) ^ 2 = 0 := by linear_combination h11 - h10 - h01 + h00
  exact q_138_ne_zero k (pow_eq_zero_iff (by omega) |>.1 (pow_eq_zero_iff (by omega) |>.1 hQ))

theorem exists_prime_dvd_G_succ_138 (k : ℕ) :
    ∃ π : S_138, Prime π ∧ π ∈ N_138 ∧ π ∣ G_138 (k + 1) := by
  classical
  have hne := G_138_succ_ne_zero k
  obtain ⟨t, ht⟩ := (UniqueFactorizationMonoid.factors_prod hne).symm.dvd
  have hmem : (UniqueFactorizationMonoid.factors (G_138 (k + 1))).prod ∈ N_138 := by
    rw [ht]; exact Ideal.mul_mem_right _ _ (G_138_mem_N (k + 1))
  obtain ⟨π, hπmem, hπN⟩ := (N_138_isPrime).multiset_prod_mem_iff_exists_mem _ |>.1 hmem
  exact ⟨π, UniqueFactorizationMonoid.prime_of_factor π hπmem, hπN,
    UniqueFactorizationMonoid.dvd_of_mem_factors hπmem⟩

/-- **Nishimura (1.3.0), the arithmetic core**: the numerator `G_{k+1}` of `α_{k+1}` does not
divide any power of `q_{k+1}` in the local ring `R = S_N`. -/
theorem key_138 {k ν : ℕ} {s a : S_138} (hs : s ∉ N_138)
    (h : q_138 k ^ ν * s = G_138 (k + 1) * a) : False := by
  obtain ⟨π, hπ, hπN, hπG⟩ := exists_prime_dvd_G_succ_138 k
  have hdvd : π ∣ q_138 k ^ ν * s := h ▸ hπG.mul_right a
  rcases hπ.2.2 _ _ hdvd with hq | hsd
  · have hqk : π ∣ q_138 k := Prime.dvd_of_dvd_pow hπ hq
    have hSk : π ∈ Sk_138 k :=
      Sk_138_mono (Nat.sub_le k 1) (mem_Sk_of_prime_dvd_q_138 hπ hqk)
    exact no_common_prime_138 k hπ hqk (dvd_G_of_dvd_G_succ_138 hSk hπG)
  · obtain ⟨t, rfl⟩ := hsd
    exact hs (Ideal.mul_mem_right _ _ hπN)

/-! ### The chain `α_k ∈ R[α_{k+1}]` (Nishimura (1.2.3)) -/

theorem G_138_succ_succ (k : ℕ) : ∃ t : S_138,
    G_138 (k + 2) = G_138 (k + 1) + q_138 (k + 1) ^ (k + 2) * t := by
  refine ⟨aa_138 0 (k + 1) * zz_138 1 (k + 1) + zz_138 0 (k + 1) * aa_138 1 (k + 1) +
      aa_138 0 (k + 1) * aa_138 1 (k + 1) * q_138 (k + 1) ^ (k + 2), ?_⟩
  rw [G_138, G_138, F_138, F_138, zz_138_succ 0 (k + 1), zz_138_succ 1 (k + 1)]
  ring

theorem algebraMap_p_138_ne_zero (k : ℕ) : algebraMap S_138 L_138 (p_138 k) ≠ 0 := fun h =>
  p_138_ne_zero k (IsFractionRing.injective S_138 L_138 (by simpa using h))

theorem alpha_138_chain (k : ℕ) : ∃ c t : S_138, c ∈ N_138 ∧
    alpha_138 k = algebraMap S_138 L_138 c *
      (alpha_138 (k + 1) - algebraMap S_138 L_138 t) := by
  obtain ⟨t, ht⟩ := G_138_succ_succ k
  refine ⟨q_138 k * p_138 (k + 1) ^ (k + 2), t,
    Ideal.mul_mem_right _ _ (q_138_mem_N k), ?_⟩
  have hq : algebraMap S_138 L_138 (q_138 k) ≠ 0 := algebraMap_q_138_ne_zero k
  have hp : algebraMap S_138 L_138 (p_138 (k + 1)) ≠ 0 := algebraMap_p_138_ne_zero (k + 1)
  have hG1 : F_138 (zz_138 0 (k + 1)) (zz_138 1 (k + 1)) = G_138 (k + 1) := rfl
  have hG2 : F_138 (zz_138 0 (k + 1 + 1)) (zz_138 1 (k + 1 + 1)) = G_138 (k + 2) := rfl
  rw [alpha_138, alpha_138, hG1, hG2, ht, q_138_succ]
  simp only [map_mul, map_add, map_pow, mul_pow]
  field_simp
  ring

/-! ### The denominator normal form `C_k ⊇ R[α_k]` -/

theorem algebraMap_ne_zero_of_notMem_N_138 {s : S_138} (hs : s ∉ N_138) :
    algebraMap S_138 L_138 s ≠ 0 := fun h => by
  have hz : s = 0 := IsFractionRing.injective S_138 L_138 (by simpa using h)
  exact hs (hz ▸ N_138.zero_mem)

theorem one_notMem_N_138 : (1 : S_138) ∉ N_138 :=
  (Ideal.ne_top_iff_one _).1 N_138_isPrime.ne_top

theorem mul_notMem_N_138 {s t : S_138} (hs : s ∉ N_138) (ht : t ∉ N_138) : s * t ∉ N_138 :=
  fun h => (N_138_isPrime.mem_or_mem h).elim hs ht

/-- `C_k = {x ∈ Q(R) : q_k^ν s x = q_k^ν r + G_{k+1} w  for some ν and some r, w, s ∈ S, s ∉ N}`,
the "denominator normal form" of `R[α_k]` (Nishimura, proof of (1.3.0)). -/
noncomputable def Ck_138 (k : ℕ) : Subring L_138 where
  carrier := {x : L_138 | ∃ (ν : ℕ) (r w s : S_138), s ∉ N_138 ∧
      algebraMap S_138 L_138 (q_138 k ^ ν * s) * x =
        algebraMap S_138 L_138 (q_138 k ^ ν * r) + algebraMap S_138 L_138 (G_138 (k + 1) * w)}
  zero_mem' := ⟨0, 0, 0, 1, one_notMem_N_138, by simp⟩
  one_mem' := ⟨0, 1, 0, 1, one_notMem_N_138, by simp⟩
  add_mem' := by
    rintro x y ⟨ν, r, w, s, hs, hx⟩ ⟨μ, r', w', s', hs', hy⟩
    refine ⟨ν + μ, s' * r + s * r', s' * q_138 k ^ μ * w + s * q_138 k ^ ν * w', s * s',
      mul_notMem_N_138 hs hs', ?_⟩
    simp only [map_mul, map_pow, map_add, pow_add] at hx hy ⊢
    linear_combination (algebraMap S_138 L_138 (q_138 k) ^ μ * algebraMap S_138 L_138 s') * hx +
      (algebraMap S_138 L_138 (q_138 k) ^ ν * algebraMap S_138 L_138 s) * hy
  mul_mem' := by
    rintro x y ⟨ν, r, w, s, hs, hx⟩ ⟨μ, r', w', s', hs', hy⟩
    refine ⟨ν + μ, r * r', q_138 k ^ ν * r * w' + q_138 k ^ μ * r' * w + G_138 (k + 1) * w * w',
      s * s', mul_notMem_N_138 hs hs', ?_⟩
    simp only [map_mul, map_pow, map_add, pow_add] at hx hy ⊢
    linear_combination (algebraMap S_138 L_138 (q_138 k) ^ μ * algebraMap S_138 L_138 s' * y) * hx +
      (algebraMap S_138 L_138 (q_138 k) ^ ν * algebraMap S_138 L_138 r +
        algebraMap S_138 L_138 (G_138 (k + 1)) * algebraMap S_138 L_138 w) * hy
  neg_mem' := by
    rintro x ⟨ν, r, w, s, hs, hx⟩
    refine ⟨ν, -r, -w, s, hs, ?_⟩
    simp only [map_mul, map_pow, map_neg] at hx ⊢
    linear_combination -hx

theorem mem_Ck_138 {k : ℕ} {x : L_138} :
    x ∈ Ck_138 k ↔ ∃ (ν : ℕ) (r w s : S_138), s ∉ N_138 ∧
      algebraMap S_138 L_138 (q_138 k ^ ν * s) * x =
        algebraMap S_138 L_138 (q_138 k ^ ν * r) + algebraMap S_138 L_138 (G_138 (k + 1) * w) :=
  Iff.rfl

theorem Rsub_le_Ck_138 (k : ℕ) : (Rsub_138 : Set L_138) ⊆ (Ck_138 k : Set L_138) := by
  rintro x ⟨a, s, hs, rfl⟩
  have hs0 : algebraMap S_138 L_138 s ≠ 0 := algebraMap_ne_zero_of_notMem_N_138 hs
  refine ⟨0, a, 0, s, hs, ?_⟩
  field_simp
  simp only [map_zero, mul_zero, add_zero, pow_zero, one_mul]

theorem alpha_mem_Ck_138 (k : ℕ) : alpha_138 k ∈ Ck_138 k := by
  refine ⟨k + 1, 0, 1, 1, one_notMem_N_138, ?_⟩
  have hq := algebraMap_q_138_ne_zero k
  have hG : F_138 (zz_138 0 (k + 1)) (zz_138 1 (k + 1)) = G_138 (k + 1) := rfl
  rw [alpha_138, hG]
  simp only [map_pow, mul_one, mul_zero, map_zero]
  field_simp
  rw [zero_add]

theorem alpha_mem_Ck_add_138 : ∀ (m j : ℕ), alpha_138 j ∈ Ck_138 (j + m)
  | 0, j => by simpa using alpha_mem_Ck_138 j
  | (m + 1), j => by
      have h := alpha_mem_Ck_add_138 m (j + 1)
      obtain ⟨c, t, _, hct⟩ := alpha_138_chain j
      have hk : j + (m + 1) = (j + 1) + m := by omega
      rw [hk, hct]
      exact Subring.mul_mem _ (Rsub_le_Ck_138 _ (Rsub_138.algebraMap_mem c))
        (Subring.sub_mem _ h (Rsub_le_Ck_138 _ (Rsub_138.algebraMap_mem t)))

theorem alpha_mem_Ck_of_le_138 {j k : ℕ} (h : j ≤ k) : alpha_138 j ∈ Ck_138 k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  exact alpha_mem_Ck_add_138 m j

/-! ### `B = ⋃_k R[α_0, …, α_k]`, and `1 ∉ M` (Nishimura (1.3.0)) -/

/-- `B_k = R[α_0, …, α_k]`. -/
noncomputable def Bk_138 (k : ℕ) : Subring L_138 :=
  Subring.closure ((Rsub_138 : Set L_138) ∪ (alpha_138 '' {j | j ≤ k}))

theorem Bk_138_mono {k l : ℕ} (h : k ≤ l) : Bk_138 k ≤ Bk_138 l :=
  Subring.closure_mono (Set.union_subset_union_right _
    (Set.image_mono (fun _ hj => le_trans hj h)))

theorem Bk_le_Ck_138 (k : ℕ) : Bk_138 k ≤ Ck_138 k := by
  refine Subring.closure_le.2 ?_
  rintro x (hx | ⟨j, hj, rfl⟩)
  · exact Rsub_le_Ck_138 k hx
  · exact alpha_mem_Ck_of_le_138 hj

theorem mem_Bk_of_mem_Bsub_138 {x : L_138} (hx : x ∈ Bsub_138) : ∃ k, x ∈ Bk_138 k := by
  have hle : Bsub_138 ≤ ⨆ k, Bk_138 k := by
    refine Subring.closure_le.2 ?_
    rintro y (hy | ⟨j, rfl⟩)
    · exact le_iSup Bk_138 0 (Subring.subset_closure (Or.inl hy))
    · exact le_iSup Bk_138 j (Subring.subset_closure (Or.inr ⟨j, Set.mem_ofPred.2 le_rfl, rfl⟩))
  exact (Subring.mem_iSup_of_directed (fun i j => ⟨max i j, Bk_138_mono (le_max_left i j),
    Bk_138_mono (le_max_right i j)⟩)).1 (hle hx)

/-- The refinement of `C_k` whose `R`-part lies in `N`; it is an `C_k`-submodule of `Q(R)`
containing `z₁, z₂, z₃` but not `1`. -/
def Jk_138 (k : ℕ) : Set L_138 :=
  {x : L_138 | ∃ (ν : ℕ) (r w s : S_138), s ∉ N_138 ∧ r ∈ N_138 ∧
      algebraMap S_138 L_138 (q_138 k ^ ν * s) * x =
        algebraMap S_138 L_138 (q_138 k ^ ν * r) + algebraMap S_138 L_138 (G_138 (k + 1) * w)}

theorem Jk_add_138 {k : ℕ} {x y : L_138} (hx : x ∈ Jk_138 k) (hy : y ∈ Jk_138 k) :
    x + y ∈ Jk_138 k := by
  obtain ⟨ν, r, w, s, hs, hr, hx⟩ := hx
  obtain ⟨μ, r', w', s', hs', hr', hy⟩ := hy
  refine ⟨ν + μ, s' * r + s * r', s' * q_138 k ^ μ * w + s * q_138 k ^ ν * w', s * s',
    mul_notMem_N_138 hs hs',
    Ideal.add_mem _ (Ideal.mul_mem_left _ _ hr) (Ideal.mul_mem_left _ _ hr'), ?_⟩
  simp only [map_mul, map_pow, map_add, pow_add] at hx hy ⊢
  linear_combination (algebraMap S_138 L_138 (q_138 k) ^ μ * algebraMap S_138 L_138 s') * hx +
    (algebraMap S_138 L_138 (q_138 k) ^ ν * algebraMap S_138 L_138 s) * hy

theorem Ck_mul_Jk_138 {k : ℕ} {x y : L_138} (hx : x ∈ Ck_138 k) (hy : y ∈ Jk_138 k) :
    x * y ∈ Jk_138 k := by
  obtain ⟨ν, r, w, s, hs, hx⟩ := hx
  obtain ⟨μ, r', w', s', hs', hr', hy⟩ := hy
  refine ⟨ν + μ, r * r', q_138 k ^ ν * r * w' + q_138 k ^ μ * r' * w + G_138 (k + 1) * w * w',
    s * s', mul_notMem_N_138 hs hs', Ideal.mul_mem_left _ _ hr', ?_⟩
  simp only [map_mul, map_pow, map_add, pow_add] at hx hy ⊢
  linear_combination (algebraMap S_138 L_138 (q_138 k) ^ μ * algebraMap S_138 L_138 s' * y) * hx +
    (algebraMap S_138 L_138 (q_138 k) ^ ν * algebraMap S_138 L_138 r +
      algebraMap S_138 L_138 (G_138 (k + 1)) * algebraMap S_138 L_138 w) * hy

theorem za_mem_Jk_138 (k : ℕ) (i : Fin 3) : algebraMap S_138 L_138 (za_138 i) ∈ Jk_138 k :=
  ⟨0, za_138 i, 0, 1, one_notMem_N_138, za_138_mem_N i, by simp⟩

theorem one_notMem_Jk_138 (k : ℕ) : (1 : L_138) ∉ Jk_138 k := by
  rintro ⟨ν, r, w, s, hs, hr, h⟩
  rw [mul_one] at h
  have h' : q_138 k ^ ν * s = q_138 k ^ ν * r + G_138 (k + 1) * w :=
    IsFractionRing.injective S_138 L_138 (by simpa using h)
  refine key_138 (k := k) (ν := ν) (s := s - r) (a := w) ?_ ?_
  · exact fun hc => hs (by simpa using Ideal.add_mem _ hc hr)
  · linear_combination h'

theorem one_notMem_M_138 : (1 : Bsub_138) ∉ M_138 := by
  intro h
  rw [M_138] at h
  obtain ⟨β, hβ⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  have hL : ∑ i, ((β i : L_138) * algebraMap S_138 L_138 (za_138 i)) = 1 := by
    have h2 := congrArg (fun b : Bsub_138 => Bsub_138.subtype b) hβ
    simpa [zB_138] using h2
  obtain ⟨k0, hk0⟩ := mem_Bk_of_mem_Bsub_138 (β 0).property
  obtain ⟨k1, hk1⟩ := mem_Bk_of_mem_Bsub_138 (β 1).property
  obtain ⟨k2, hk2⟩ := mem_Bk_of_mem_Bsub_138 (β 2).property
  set k := max k0 (max k1 k2) with hkdef
  have hb : ∀ i : Fin 3, (β i : L_138) ∈ Ck_138 k := by
    intro i
    fin_cases i
    · exact Bk_le_Ck_138 k (Bk_138_mono (le_max_left _ _) hk0)
    · exact Bk_le_Ck_138 k (Bk_138_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hk1)
    · exact Bk_le_Ck_138 k (Bk_138_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hk2)
  refine one_notMem_Jk_138 k ?_
  rw [← hL, Fin.sum_univ_three]
  exact Jk_add_138 (Jk_add_138 (Ck_mul_Jk_138 (hb 0) (za_mem_Jk_138 k 0))
    (Ck_mul_Jk_138 (hb 1) (za_mem_Jk_138 k 1))) (Ck_mul_Jk_138 (hb 2) (za_mem_Jk_138 k 2))

/-! ### `B = R + M`, and `M` is maximal (Nishimura, Lemma 1.3) -/

/-- `S → B`. -/
noncomputable def toB_138 : S_138 →+* Bsub_138 :=
  RingHom.codRestrict (algebraMap S_138 L_138) Bsub_138 algebraMap_mem_Bsub_138

theorem mem_M_of_mem_N_138 {c : S_138} (hc : c ∈ N_138) : toB_138 c ∈ M_138 := by
  have hle : N_138 ≤ Ideal.comap toB_138 M_138 := by
    rw [N_138_eq_span]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i, rfl⟩
  exact hle hc

/-- `M`, viewed inside `Q(R)`. -/
def Mset_138 : Set L_138 := {y | ∃ h : y ∈ Bsub_138, (⟨y, h⟩ : Bsub_138) ∈ M_138}

theorem Mset_mem_Bsub_138 {x : L_138} (hx : x ∈ Mset_138) : x ∈ Bsub_138 := hx.1

theorem Mset_zero_138 : (0 : L_138) ∈ Mset_138 := ⟨Bsub_138.zero_mem, M_138.zero_mem⟩

theorem Mset_add_138 {x y : L_138} (hx : x ∈ Mset_138) (hy : y ∈ Mset_138) :
    x + y ∈ Mset_138 :=
  ⟨Bsub_138.add_mem hx.1 hy.1, Ideal.add_mem _ hx.2 hy.2⟩

theorem Mset_neg_138 {x : L_138} (hx : x ∈ Mset_138) : -x ∈ Mset_138 :=
  ⟨Bsub_138.neg_mem hx.1, neg_mem hx.2⟩

theorem Mset_mul_right_138 {x y : L_138} (hx : x ∈ Mset_138) (hy : y ∈ Bsub_138) :
    x * y ∈ Mset_138 :=
  ⟨Bsub_138.mul_mem hx.1 hy, Ideal.mul_mem_right (⟨y, hy⟩ : Bsub_138) _ hx.2⟩

theorem Mset_mul_left_138 {x y : L_138} (hx : x ∈ Bsub_138) (hy : y ∈ Mset_138) :
    x * y ∈ Mset_138 :=
  ⟨Bsub_138.mul_mem hx hy.1, Ideal.mul_mem_left _ (⟨x, hx⟩ : Bsub_138) hy.2⟩

theorem mem_Mset_of_mem_N_138 {c : S_138} (hc : c ∈ N_138) :
    algebraMap S_138 L_138 c ∈ Mset_138 :=
  ⟨algebraMap_mem_Bsub_138 c, mem_M_of_mem_N_138 hc⟩

theorem one_notMem_Mset_138 : (1 : L_138) ∉ Mset_138 := by
  rintro ⟨h1, h2⟩
  exact one_notMem_M_138 h2

/-- Each `α_k` lies in `M`: `α_k = c_k(α_{k+1} - t_k)` with `c_k = q_k p_{k+1}^{k+2} ∈ N`
(Nishimura (1.2.2)). -/
theorem alpha_mem_Mset_138 (k : ℕ) : alpha_138 k ∈ Mset_138 := by
  obtain ⟨c, t, hcN, hct⟩ := alpha_138_chain k
  rw [hct]
  exact Mset_mul_right_138 (mem_Mset_of_mem_N_138 hcN)
    (Subring.sub_mem _ (alpha_mem_Bsub_138 (k + 1)) (algebraMap_mem_Bsub_138 t))

theorem inv_algebraMap_mem_Rsub_138 {s : S_138} (hs : s ∈ N_138.primeCompl) :
    (algebraMap S_138 L_138 s)⁻¹ ∈ Rsub_138 := ⟨1, s, hs, by simp⟩

/-- **`B = R + M`**: every element of `B` is congruent mod `M` to an element of `R`, because
`B` is generated over `R` by the `α_k`, all of which lie in `M`. -/
theorem exists_rsub_of_mem_Bsub_138 {x : L_138} (hx : x ∈ Bsub_138) :
    ∃ r ∈ Rsub_138, x - r ∈ Mset_138 := by
  induction hx using Subring.closure_induction with
  | mem y hy =>
      rcases hy with hy | ⟨j, rfl⟩
      · exact ⟨y, hy, by simpa using Mset_zero_138⟩
      · exact ⟨0, Rsub_138.zero_mem, by simpa using alpha_mem_Mset_138 j⟩
  | zero => exact ⟨0, Rsub_138.zero_mem, by simpa using Mset_zero_138⟩
  | one => exact ⟨1, Rsub_138.one_mem, by simpa using Mset_zero_138⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨r, hr, h1⟩ := ihx
      obtain ⟨r', hr', h2⟩ := ihy
      refine ⟨r + r', Rsub_138.add_mem hr hr', ?_⟩
      have he : x + y - (r + r') = (x - r) + (y - r') := by ring
      rw [he]; exact Mset_add_138 h1 h2
  | neg x _ ih =>
      obtain ⟨r, hr, h1⟩ := ih
      refine ⟨-r, Rsub_138.neg_mem hr, ?_⟩
      have he : -x - -r = -(x - r) := by ring
      rw [he]; exact Mset_neg_138 h1
  | mul x y _ hy ihx ihy =>
      obtain ⟨r, hr, h1⟩ := ihx
      obtain ⟨r', hr', h2⟩ := ihy
      refine ⟨r * r', Rsub_138.mul_mem hr hr', ?_⟩
      have he : x * y - r * r' = (x - r) * y + r * (y - r') := by ring
      rw [he]
      exact Mset_add_138 (Mset_mul_right_138 h1 hy) (Mset_mul_left_138 (Rsub_le_Bsub_138 hr) h2)

/-- **Nishimura, Lemma 1.3**: `M = (z₁,z₂,z₃)B` is a maximal ideal of `B`. -/
theorem M_138_isMaximal : M_138.IsMaximal := by
  refine Ideal.Quotient.maximal_of_isField _ ⟨⟨0, 1, ?_⟩, mul_comm, ?_⟩
  · intro hcon
    exact one_notMem_M_138 (Ideal.Quotient.eq_zero_iff_mem.1 hcon.symm)
  · intro a ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hbM : b ∉ M_138 := fun hb => ha (Ideal.Quotient.eq_zero_iff_mem.2 hb)
    obtain ⟨r, hr, hbr⟩ := exists_rsub_of_mem_Bsub_138 b.property
    obtain ⟨a', s', hs', rfl⟩ := hr
    have hs'0 : algebraMap S_138 L_138 s' ≠ 0 := algebraMap_ne_zero_of_notMem_N_138 hs'
    have ha'N : a' ∉ N_138 := by
      intro hcon
      refine hbM ?_
      have hmem : (b : L_138) ∈ Mset_138 := by
        have he : (b : L_138) = ((b : L_138) - algebraMap S_138 L_138 a' *
            (algebraMap S_138 L_138 s')⁻¹) + algebraMap S_138 L_138 a' *
            (algebraMap S_138 L_138 s')⁻¹ := by ring
        rw [he]
        exact Mset_add_138 hbr (Mset_mul_right_138 (mem_Mset_of_mem_N_138 hcon)
          (Rsub_le_Bsub_138 (inv_algebraMap_mem_Rsub_138 hs')))
      obtain ⟨hb1, hb2⟩ := hmem
      exact (Subtype.ext rfl : (⟨(b : L_138), hb1⟩ : Bsub_138) = b) ▸ hb2
    have ha'0 : algebraMap S_138 L_138 a' ≠ 0 := algebraMap_ne_zero_of_notMem_N_138 ha'N
    set c : L_138 := algebraMap S_138 L_138 s' * (algebraMap S_138 L_138 a')⁻¹ with hc
    have hcR : c ∈ Rsub_138 := ⟨s', a', ha'N, rfl⟩
    refine ⟨Ideal.Quotient.mk M_138 ⟨c, Rsub_le_Bsub_138 hcR⟩, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk M_138)]
    refine Ideal.Quotient.eq.2 ?_
    have hgoal : ((b : L_138) * c - 1) ∈ Mset_138 := by
      have hrc : algebraMap S_138 L_138 a' * (algebraMap S_138 L_138 s')⁻¹ * c = 1 := by
        rw [hc]; field_simp
      have he : (b : L_138) * c - 1 =
          ((b : L_138) - algebraMap S_138 L_138 a' * (algebraMap S_138 L_138 s')⁻¹) * c := by
        rw [sub_mul, hrc]
      rw [he]
      exact Mset_mul_right_138 hbr (Rsub_le_Bsub_138 hcR)
    obtain ⟨h1, h2⟩ := hgoal
    exact (Subtype.ext rfl :
      (⟨(b : L_138) * c - 1, h1⟩ : Bsub_138) = b * ⟨c, Rsub_le_Bsub_138 hcR⟩ - 1) ▸ h2

end DartLean
