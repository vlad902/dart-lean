module

public import DartLean.Slop.Rings.R_138.EmbeddingDim
public import DartLean.Slop.Rings.R_138.Noetherian
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic.Continuity.Init
public import DartLean.Slop.Rings.R_138.PrimeChain

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000138`: the elements `ζ₁, ζ₂, ζ₃` of the completion `Â`

Nishimura's Theorem 1.4 identifies `Â` with `K[[ζ₁,ζ₂,ζ₃]]/(ζ₁ζ₂)`, where
`ζ_i = z_i + ∑_k a_{ik} q_k^{ε_k}`.  **This file does not prove the structure theorem.**  It
proves the three facts about the `ζ_i` that the downstream property cells actually consume, each
of which is an elementary convergence statement:

1. **`ζ_i` exists** (`zeta_138`).  `z_{i,k} = z_i + ∑_{j<k} a_{ij} q_j^{j+1}` is an `𝔪`-adic
   Cauchy sequence in `A`, because `q_j ∈ N ⊆ 𝔪` gives `q_j^{j+1} ∈ 𝔪^{j+1}`; so it defines an
   element of `AdicCompletion 𝔪 A` through Mathlib's `AdicCompletion.mkₐ`.
2. **`ζ₁ζ₂ = 0`** (`zeta_138_mul_eq_zero`).  This is the relation of Theorem 1.4, and it is *only*
   a convergence statement: `G_{k+1} = z_{1,k+1} z_{2,k+1} = q_k^{k+1}·α_k` with `α_k ∈ B ⊆ A`
   (that is the definition of `α_k`), so `G_{k+1} ∈ 𝔪^{k+1}`, i.e. the level-`n` value of
   `ζ₁ζ₂` vanishes in `A ⧸ 𝔪^n` for every `n`.
3. **`z₁, z₂, z₃` stay independent modulo `𝔪̂²`** (`exists_coeff_relation_A_138`).
   `EmbeddingDim.lean`'s `linform_notMem_Msq_138` says no `S`-linear form `∑ cⱼzⱼ` with some
   `cᵢ ∉ N` lies in `M²`; here it is transported across the localization `B → A` and made to
   absorb an arbitrary `A`-coefficient, in a two-term shape (used for `ζ₂ ∤ ζ₁`).

   **Caution about indexing.**  With Nishimura's `ε_k = k` and this file's `0`-based convention,
   the *first* correction term is `a_{i,0}·q_0^1 = a_{i,0}(z₁+z₂+z₃)`, which is in `𝔪` but **not**
   in `𝔪²`.  So `ζ_i ≢ z_i (mod 𝔪̂²)`; what is true is `ζ_i ≡ ∑_j (δ_{ij} + a_{i,0}) z_j`, a
   linear form whose coefficient matrix `I + a_{·,0}·𝟙ᵀ` is again invertible enough for
   `linform_notMem_Msq_138` to bite (`Lin_138`, `cLin_138` below).
-/

/-! ### `S → A = B_M`, and the `𝔪`-adic filtration -/

/-- The composite `S → B → A = B_M`. -/
noncomputable def toA_138 : S_138 →+* R_138 := (algebraMap Bsub_138 R_138).comp toB_138

theorem toA_138_apply (s : S_138) : toA_138 s = algebraMap Bsub_138 R_138 (toB_138 s) := rfl

theorem toA_138_za (i : Fin 3) : toA_138 (za_138 i) = zA_138 i := rfl

/-- `𝔪 = M·A`. -/
theorem M_138_map_eq_maximalIdeal :
    Ideal.map (algebraMap Bsub_138 R_138) M_138 = IsLocalRing.maximalIdeal R_138 :=
  Localization.AtPrime.map_eq_maximalIdeal

/-- `N^n` lands in `M^n`. -/
theorem toB_mem_M_pow {n : ℕ} {x : S_138} (hx : x ∈ N_138 ^ n) : toB_138 x ∈ M_138 ^ n := by
  have h1 : Ideal.map toB_138 N_138 ≤ M_138 :=
    Ideal.map_le_iff_le_comap.2 fun c hc => mem_M_of_mem_N_138 hc
  have h2 : ∀ m : ℕ, (Ideal.map toB_138 N_138) ^ m ≤ M_138 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih h1
  have h3 : Ideal.map toB_138 (N_138 ^ n) ≤ M_138 ^ n := by
    rw [Ideal.map_pow]; exact h2 n
  exact h3 (Ideal.mem_map_of_mem _ hx)

/-- `N^n` lands in `𝔪^n`. -/
theorem toA_mem_maximalIdeal_pow {n : ℕ} {x : S_138} (hx : x ∈ N_138 ^ n) :
    toA_138 x ∈ IsLocalRing.maximalIdeal R_138 ^ n := by
  have h : algebraMap Bsub_138 R_138 (toB_138 x)
      ∈ Ideal.map (algebraMap Bsub_138 R_138) (M_138 ^ n) :=
    Ideal.mem_map_of_mem _ (toB_mem_M_pow hx)
  rwa [Ideal.map_pow, M_138_map_eq_maximalIdeal] at h

/-! ### `ζ_i` as an `𝔪`-adic Cauchy sequence -/

/-- `z_{i,n} − z_{i,m} = ∑_{m ≤ j < n} a_{ij} q_j^{j+1} ∈ N^m`. -/
theorem zz_138_sub_mem_N_pow (i : Fin 3) {m n : ℕ} (h : m ≤ n) :
    zz_138 i n - zz_138 i m ∈ N_138 ^ m := by
  have hsum : zz_138 i n - zz_138 i m
      = ∑ j ∈ Finset.Ico m n, aa_138 i j * q_138 j ^ (j + 1) := by
    rw [Finset.sum_Ico_eq_sub _ h, zz_138, zz_138]
    ring
  rw [hsum]
  refine Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ ?_
  have hjm : m ≤ j := (Finset.mem_Ico.1 hj).1
  exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow (q_138_mem_N j) (j + 1))

theorem zz_138_isAdicCauchy (i : Fin 3) :
    AdicCompletion.IsAdicCauchy (IsLocalRing.maximalIdeal R_138) R_138
      (fun n => toA_138 (zz_138 i n)) := by
  intro m n hmn
  rw [SModEq.sub_mem]
  have hsmul : ((IsLocalRing.maximalIdeal R_138) ^ m • ⊤ : Submodule R_138 R_138)
      = (IsLocalRing.maximalIdeal R_138) ^ m := by simp
  rw [hsmul]
  have h : toA_138 (zz_138 i m) - toA_138 (zz_138 i n)
      = -toA_138 (zz_138 i n - zz_138 i m) := by rw [map_sub]; ring
  rw [h]
  exact neg_mem (toA_mem_maximalIdeal_pow (zz_138_sub_mem_N_pow i hmn))

/-- The `𝔪`-adic Cauchy sequence `(z_{i,n})_n` in `A`. -/
noncomputable def zetaCauchy_138 (i : Fin 3) :
    AdicCompletion.AdicCauchySequence (IsLocalRing.maximalIdeal R_138) R_138 :=
  ⟨fun n => toA_138 (zz_138 i n), zz_138_isAdicCauchy i⟩

/-- **`ζ_i = z_i + ∑_k a_{ik} q_k^{k+1} ∈ Â`** (Part 1 of Nishimura's Theorem 1.4). -/
noncomputable def zeta_138 (i : Fin 3) :
    AdicCompletion (IsLocalRing.maximalIdeal R_138) R_138 :=
  AdicCompletion.mkₐ (IsLocalRing.maximalIdeal R_138) (zetaCauchy_138 i)

/-- The level-`n` value of `ζ_i` is `z_{i,n} mod 𝔪^n`. -/
theorem evalₐ_zeta_138 (i : Fin 3) (n : ℕ) :
    AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R_138) n (zeta_138 i)
      = Ideal.Quotient.mk _ (toA_138 (zz_138 i n)) :=
  AdicCompletion.evalₐ_mkₐ _ n _

/-! ### `ζ₁ζ₂ = 0` -/

/-- **`G_{k+1} = q_k^{k+1}·α_k` inside `B`** — this is literally the definition of `α_k`, once
the division in `Q(R)` is cleared. -/
theorem toB_G_succ_138 (k : ℕ) :
    toB_138 (G_138 (k + 1))
      = toB_138 (q_138 k) ^ (k + 1) * ⟨alpha_138 k, alpha_mem_Bsub_138 k⟩ := by
  refine Subtype.ext ?_
  change algebraMap S_138 L_138 (G_138 (k + 1))
    = (algebraMap S_138 L_138 (q_138 k)) ^ (k + 1) * alpha_138 k
  rw [alpha_138, G_138, mul_comm,
    div_mul_cancel₀ _ (pow_ne_zero (k + 1) (algebraMap_q_138_ne_zero k))]

/-- **`G_n ∈ 𝔪^n`** — the whole content of `ζ₁ζ₂ = 0`. -/
theorem toA_G_mem_maximalIdeal_pow (n : ℕ) :
    toA_138 (G_138 n) ∈ IsLocalRing.maximalIdeal R_138 ^ n := by
  match n with
  | 0 => simp
  | (k + 1) =>
      rw [toA_138_apply, toB_G_succ_138 k, map_mul, map_pow]
      refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ (k + 1))
      have := toA_mem_maximalIdeal_pow (n := 1) (x := q_138 k)
        (by simpa using q_138_mem_N k)
      simpa [toA_138_apply] using this

/-- **The key relation `ζ₁ζ₂ = 0` in `Â`.** -/
theorem zeta_138_mul_eq_zero : zeta_138 0 * zeta_138 1 = 0 := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [map_mul, map_zero, evalₐ_zeta_138, evalₐ_zeta_138, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]
  have he : toA_138 (zz_138 0 n) * toA_138 (zz_138 1 n) = toA_138 (G_138 n) := by
    rw [G_138, F_138, map_mul]
  rw [he]
  exact toA_G_mem_maximalIdeal_pow n

/-! ### The linear part of `z_{i,2}` -/

/-- The coefficients of the linear part of `ζ_i`: `ζ_i ≡ ∑_j (δ_{ij} + a_{i,0}) z_j (mod 𝔪̂²)`. -/
noncomputable def cLin_138 (i j : Fin 3) : S_138 := (if i = j then 1 else 0) + aa_138 i 0

/-- The linear part of `ζ_i`. -/
noncomputable def Lin_138 (i : Fin 3) : S_138 := ∑ j, cLin_138 i j * za_138 j

theorem Lin_138_eq (i : Fin 3) : Lin_138 i = za_138 i + aa_138 i 0 * q_138 0 := by
  rw [DartLean.q_138_zero_eq', Lin_138]
  fin_cases i <;> simp [cLin_138, Fin.sum_univ_three] <;> ring

theorem zz_138_two_eq (i : Fin 3) :
    zz_138 i 2 = Lin_138 i + aa_138 i 1 * q_138 1 ^ 2 := by
  rw [Lin_138_eq, zz_138]
  rw [show (2 : ℕ) = 0 + 1 + 1 by rfl]
  simp [Finset.sum_range_succ]
  ring

theorem zz_138_two_sub_Lin_138 (i : Fin 3) : zz_138 i 2 - Lin_138 i ∈ N_138 ^ 2 := by
  rw [zz_138_two_eq]
  have : Lin_138 i + aa_138 i 1 * q_138 1 ^ 2 - Lin_138 i = aa_138 i 1 * q_138 1 ^ 2 := by ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (q_138_mem_N 1) 2)

theorem toA_zz_two_sub_Lin_138 (i : Fin 3) :
    toA_138 (zz_138 i 2) - toA_138 (Lin_138 i) ∈ IsLocalRing.maximalIdeal R_138 ^ 2 := by
  rw [← map_sub]
  exact toA_mem_maximalIdeal_pow (zz_138_two_sub_Lin_138 i)

theorem aa_138_notMem_N (i : Fin 3) (k : ℕ) : aa_138 i k ∉ N_138 := by
  intro h
  have : evalZ_138 (aa_138 i k) = 0 := h
  rw [aa_138, evalZ_138_inl] at this
  exact (MvPolynomial.X_ne_zero (R := ℚ) (i, k)) this

/-! ### Independence of `z₁, z₂, z₃` modulo the square of the maximal ideal -/

/-- **The two-term form of `linform_notMem_Msq_138`, in `B`.**  If `x·(∑cⱼzⱼ) − y·(∑dⱼzⱼ) ∈ M²`
with `x ∉ M`, then there are `u ∉ N` and `w` with `u·cᵢ ≡ w·dᵢ (mod N)` for every `i`. -/
theorem exists_coeff_relation_138 {c d : Fin 3 → S_138} {x y : Bsub_138} (hx : x ∉ M_138)
    (h : x * toB_138 (∑ j, c j * za_138 j) - y * toB_138 (∑ j, d j * za_138 j) ∈ M_138 ^ 2) :
    ∃ u w : S_138, u ∉ N_138 ∧ ∀ i, u * c i - w * d i ∈ N_138 := by
  classical
  obtain ⟨a₁, t₁, ht₁, ha₁, hm₁⟩ := exists_num_den_notMem_138 hx
  obtain ⟨a₂, t₂, ht₂, hm₂⟩ := exists_num_den_138 y
  refine ⟨a₁ * t₂, a₂ * t₁, mul_notMem_N_138 ha₁ ht₂, ?_⟩
  have hlcM : toB_138 (∑ j, c j * za_138 j) ∈ M_138 := mem_M_of_mem_N_138
    (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (za_138_mem_N j))
  have hldM : toB_138 (∑ j, d j * za_138 j) ∈ M_138 := mem_M_of_mem_N_138
    (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (za_138_mem_N j))
  have h1 : (toB_138 t₁ * x - toB_138 a₁) * (toB_138 t₂ * toB_138 (∑ j, c j * za_138 j))
      ∈ M_138 ^ 2 := by
    rw [pow_two]; exact Ideal.mul_mem_mul hm₁ (Ideal.mul_mem_left _ _ hlcM)
  have h2 : (toB_138 t₂ * y - toB_138 a₂) * (toB_138 t₁ * toB_138 (∑ j, d j * za_138 j))
      ∈ M_138 ^ 2 := by
    rw [pow_two]; exact Ideal.mul_mem_mul hm₂ (Ideal.mul_mem_left _ _ hldM)
  have h3 : toB_138 t₁ * toB_138 t₂ *
      (x * toB_138 (∑ j, c j * za_138 j) - y * toB_138 (∑ j, d j * za_138 j)) ∈ M_138 ^ 2 :=
    Ideal.mul_mem_left _ _ h
  have hmem : (-((toB_138 t₁ * x - toB_138 a₁) * (toB_138 t₂ * toB_138 (∑ j, c j * za_138 j)))
      + (toB_138 t₂ * y - toB_138 a₂) * (toB_138 t₁ * toB_138 (∑ j, d j * za_138 j))
      + toB_138 t₁ * toB_138 t₂ *
        (x * toB_138 (∑ j, c j * za_138 j) - y * toB_138 (∑ j, d j * za_138 j)))
      ∈ M_138 ^ 2 :=
    Ideal.add_mem _ (Ideal.add_mem _ (neg_mem h1) h2) h3
  have hexp : (∑ j, (a₁ * t₂ * c j - a₂ * t₁ * d j) * za_138 j)
      = a₁ * t₂ * (∑ j, c j * za_138 j) - a₂ * t₁ * (∑ j, d j * za_138 j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have heq : toB_138 (∑ j, (a₁ * t₂ * c j - a₂ * t₁ * d j) * za_138 j)
      = -((toB_138 t₁ * x - toB_138 a₁) * (toB_138 t₂ * toB_138 (∑ j, c j * za_138 j)))
        + (toB_138 t₂ * y - toB_138 a₂) * (toB_138 t₁ * toB_138 (∑ j, d j * za_138 j))
        + toB_138 t₁ * toB_138 t₂ *
          (x * toB_138 (∑ j, c j * za_138 j) - y * toB_138 (∑ j, d j * za_138 j)) := by
    rw [hexp, map_sub, map_mul, map_mul, map_mul, map_mul]
    ring
  intro i
  by_contra hcon
  refine linform_notMem_Msq_138 (fun j => a₁ * t₂ * c j - a₂ * t₁ * d j) i hcon ?_
  rw [heq]
  exact hmem

/-- **The two-term form in `A = B_M`**, with an arbitrary coefficient `v ∈ A`.  This is the
transported form of `linform_notMem_Msq_138` that the `PROP_000119` refutation consumes. -/
theorem exists_coeff_relation_A_138 {c d : Fin 3 → S_138} {v : R_138}
    (h : toA_138 (∑ j, c j * za_138 j) - v * toA_138 (∑ j, d j * za_138 j)
      ∈ IsLocalRing.maximalIdeal R_138 ^ 2) :
    ∃ u w : S_138, u ∉ N_138 ∧ ∀ i, u * c i - w * d i ∈ N_138 := by
  classical
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj (M := M_138.primeCompl) v
  have hme := Ideal.mul_mem_left (IsLocalRing.maximalIdeal R_138 ^ 2)
    (algebraMap Bsub_138 R_138 (s : Bsub_138)) h
  have heq : algebraMap Bsub_138 R_138
      ((s : Bsub_138) * toB_138 (∑ j, c j * za_138 j) - b * toB_138 (∑ j, d j * za_138 j))
      = algebraMap Bsub_138 R_138 (s : Bsub_138) *
        (toA_138 (∑ j, c j * za_138 j) - v * toA_138 (∑ j, d j * za_138 j)) := by
    rw [map_sub, map_mul, map_mul, ← toA_138_apply, ← toA_138_apply, ← hbs]
    ring
  have hmul : algebraMap Bsub_138 R_138
      ((s : Bsub_138) * toB_138 (∑ j, c j * za_138 j) - b * toB_138 (∑ j, d j * za_138 j))
      ∈ IsLocalRing.maximalIdeal R_138 ^ 2 := by rw [heq]; exact hme
  rw [← M_138_map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff M_138.primeCompl R_138] at hmul
  obtain ⟨s', hs', hmem⟩ := hmul
  have hxM : s' * (s : Bsub_138) ∉ M_138 := by
    intro hc
    rcases M_138_isMaximal.isPrime.mem_or_mem hc with h1 | h1
    · exact hs' h1
    · exact s.property h1
  refine exists_coeff_relation_138 (x := s' * (s : Bsub_138)) (y := s' * b) hxM ?_
  have hre : s' * (s : Bsub_138) * toB_138 (∑ j, c j * za_138 j)
      - s' * b * toB_138 (∑ j, d j * za_138 j)
      = s' * ((s : Bsub_138) * toB_138 (∑ j, c j * za_138 j)
        - b * toB_138 (∑ j, d j * za_138 j)) := by ring
  rw [hre]
  exact hmem

/-- **`ζ_i ≠ 0`**: `ζ_i` has a nonzero linear part, so it is not even in `𝔪̂²`. -/
theorem zeta_138_ne_zero (i : Fin 3) : zeta_138 i ≠ 0 := by
  classical
  intro h0
  have hlev : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R_138) 2 (zeta_138 i) = 0 := by
    rw [h0, map_zero]
  rw [evalₐ_zeta_138] at hlev
  have hmem : toA_138 (zz_138 i 2) ∈ IsLocalRing.maximalIdeal R_138 ^ 2 :=
    (Ideal.Quotient.eq_zero_iff_mem).1 hlev
  have hLin : toA_138 (Lin_138 i) ∈ IsLocalRing.maximalIdeal R_138 ^ 2 := by
    have hd := Ideal.sub_mem _ hmem (toA_zz_two_sub_Lin_138 i)
    simpa using hd
  obtain ⟨u, w, hu, hrel⟩ := exists_coeff_relation_A_138 (c := cLin_138 i) (d := fun _ => 0)
    (v := 0) (by simpa [Lin_138] using hLin)
  obtain ⟨j, hj⟩ := exists_ne i
  have hij := hrel j
  simp only [mul_zero, sub_zero] at hij
  have hcj : cLin_138 i j = aa_138 i 0 := by simp [cLin_138, Ne.symm hj]
  rw [hcj] at hij
  rcases N_138_isPrime.mem_or_mem hij with h1 | h1
  · exact hu h1
  · exact aa_138_notMem_N i 0 h1

/-- **`ζ₂ ∤ ζ₁` in `Â`.**  This is the independence of `ζ₁, ζ₂` modulo `𝔪̂²`: a factorization
`ζ₁ = w·ζ₂` would, at level `2`, exhibit a linear form `∑cⱼzⱼ` with a coefficient outside `N`
inside `𝔪²`. -/
theorem zeta_138_not_dvd : ¬ zeta_138 1 ∣ zeta_138 0 := by
  classical
  rintro ⟨w, hw⟩
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R_138) 2 w)
  have hlev := congrArg (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R_138) 2) hw
  rw [map_mul, evalₐ_zeta_138, evalₐ_zeta_138, ← hv] at hlev
  have hsub : toA_138 (zz_138 0 2) - v * toA_138 (zz_138 1 2)
      ∈ IsLocalRing.maximalIdeal R_138 ^ 2 := by
    rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    simpa [mul_comm] using hlev
  have hmain : toA_138 (Lin_138 0) - v * toA_138 (Lin_138 1)
      ∈ IsLocalRing.maximalIdeal R_138 ^ 2 := by
    have e : toA_138 (Lin_138 0) - v * toA_138 (Lin_138 1)
        = (toA_138 (zz_138 0 2) - v * toA_138 (zz_138 1 2))
          - (toA_138 (zz_138 0 2) - toA_138 (Lin_138 0))
          + v * (toA_138 (zz_138 1 2) - toA_138 (Lin_138 1)) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.sub_mem _ hsub (toA_zz_two_sub_Lin_138 0))
      (Ideal.mul_mem_left _ _ (toA_zz_two_sub_Lin_138 1))
  obtain ⟨u, w', hu, hrel⟩ := exists_coeff_relation_A_138 (c := cLin_138 0) (d := cLin_138 1)
    (v := v) (by simpa [Lin_138] using hmain)
  have h0 := hrel 0
  have h2 := hrel 2
  refine hu ?_
  have hd := Ideal.sub_mem _ h0 h2
  have e : u * cLin_138 0 0 - w' * cLin_138 1 0 - (u * cLin_138 0 2 - w' * cLin_138 1 2) = u := by
    simp only [cLin_138]
    norm_num
    ring
  rwa [e] at hd

end DartLean
