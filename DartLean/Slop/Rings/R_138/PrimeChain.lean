module

public import Mathlib.Algebra.MvPolynomial.Division

public import DartLean.Slop.Rings.R_138.Subsets
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # `RING_000138`: a nonzero non-maximal prime, i.e. `dim A ≥ 2`

This is the lower half of Nishimura's Theorem 1.4 for `RING_000138`, obtained **without** the
structure theorem `Â ≅ K[[ζ₁,ζ₂,ζ₃]]/(ζ₁ζ₂)`.  What is proved is

> **`z₁` divides no power of `z₂` in `A = B_M`** (`zA_zero_not_dvd_pow_138`),

so `z₂ ∉ √(z₁A)`, some prime `P` of `A` contains `z₁` but not `z₂`, and `(0) ⊊ P ⊊ 𝔪` is a chain
of length two (`R_138_two_le_ringKrullDim`).

The proof runs entirely inside the `Cₖ`/`Jₖ` machinery of `MaximalIdeal.lean`.  Suppose
`s·z₂ⁿ = z₁·c` with `s ∈ B ∖ M` and `c ∈ B`.  Two new ingredients:

1. **`exists_Ck_rep_notMem_N_138`** — an element of `B ∖ M` has a `C_k`-representation
   `q_k^ν σ s = q_k^ν r + G_{k+1} w` whose `R`-part `r` is *outside* `N`.  (`B = R + M`, the `R`-part
   is a unit of `R`, and `M ⊆ J_k` contributes an `R`-part inside `N`.)
2. Clearing denominators in `s·z₂ⁿ = z₁·c` and cancelling the `q_k`-powers against `G_{k+1}`
   (`G_dvd_of_dvd_q_pow_mul_138`) yields `u·z₂ⁿ ∈ (z₁, G_{k+1})S` with `u ∉ N`, which
   **`mem_N_of_mul_za_pow_mem_138`** refutes: killing `z₁` leaves `θ(G_{k+1})`, which is *not*
   divisible by the prime `z₂` because the test map `ev : S → ℚ[{a}][X]` (`z₁, z₂ ↦ 0`, `z₃ ↦ X`)
   sends `G_{k+1}` to a series whose `X²`-coefficient is `a_{1,0}a_{2,0} ≠ 0`.  As `θ(G_{k+1}) ∈ N`,
   `θ(G_{k+1}) ∣ θ(u)` forces `u ∈ N`.

The `X²`-coefficient computation is where the specific shape `F = Z₁Z₂` and Nishimura's
`ε_k = k` enter: modulo `(z₁,z₂)` one has `z_{1,k+1} ≡ a_{1,0}z₃ + O(z₃⁴)` and
`z_{2,k+1} ≡ a_{2,0}z₃ + O(z₃⁴)`, so `G_{k+1} ≡ a_{1,0}a_{2,0}z₃² (mod z₃³)`. -/

/-! ### The test homomorphism `ev : S → K₀[{a}][X]`, `z₁, z₂ ↦ 0`, `z₃ ↦ X` -/

/-- `ℚ[{a_{ik}}][X]`, the target of the "order in `z₃` after killing `z₁, z₂`" test map. -/
abbrev PS_138 : Type := Polynomial (MvPolynomial (Fin 3 × ℕ) ℚ)

noncomputable def evVar_138 : Var_138 → PS_138
  | Sum.inl ij => Polynomial.C (MvPolynomial.X ij)
  | Sum.inr i => if i = 2 then Polynomial.X else 0

/-- `ev : S → ℚ[{a}][X]` kills `z₁` and `z₂` and sends `z₃ ↦ X`. -/
noncomputable def ev_138 : S_138 →ₐ[ℚ] PS_138 := aeval evVar_138

@[simp] theorem ev_138_za (i : Fin 3) :
    ev_138 (za_138 i) = if i = 2 then Polynomial.X else 0 := by
  simp [ev_138, za_138, evVar_138]

@[simp] theorem ev_138_aa (i : Fin 3) (k : ℕ) :
    ev_138 (aa_138 i k) = Polynomial.C (MvPolynomial.X (i, k)) := by
  simp [ev_138, aa_138, evVar_138]

theorem ev_138_dvd_of_mem_N {x : S_138} (hx : x ∈ N_138) : (Polynomial.X : PS_138) ∣ ev_138 x := by
  have hle : N_138 ≤ Ideal.comap (ev_138 : S_138 →+* PS_138) (Ideal.span {(Polynomial.X : PS_138)}) := by
    rw [N_138_eq_span, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [Ideal.mem_span_singleton, RingHom.coe_coe, ev_138_za]
    split <;> simp
  exact Ideal.mem_span_singleton.1 (hle hx)

theorem q_138_zero_eq' : q_138 0 = za_138 0 + za_138 1 + za_138 2 := by
  simp [q_138, p_138_zero, p1_138]

theorem ev_138_q_zero : ev_138 (q_138 0) = (Polynomial.X : PS_138) := by
  rw [q_138_zero_eq']
  simp

theorem ev_138_q_dvd (k : ℕ) : (Polynomial.X : PS_138) ^ (k + 1) ∣ ev_138 (q_138 k) := by
  simp only [q_138, map_prod]
  have h : (Polynomial.X : PS_138) ^ (k + 1)
      = ∏ _j ∈ Finset.range (k + 1), (Polynomial.X : PS_138) := by
    simp
  rw [h]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ev_138_dvd_of_mem_N (p_138_mem_N j)

/-- `ev (z_{i,k+1}) = a_{i,0}·X + (a multiple of `X⁴`)` for `i = 1, 2`: the `j = 0` correction
term `a_{i,0}·q_0 = a_{i,0}(z₁+z₂+z₃)` contributes `a_{i,0}X`, while for `j ≥ 1` the term
`a_{i,j} q_j^{j+1}` is divisible by `X^{(j+1)²}` with `(j+1)² ≥ 4`. -/
theorem ev_138_zz_succ {i : Fin 3} (hi : i ≠ 2) (k : ℕ) :
    ∃ e : PS_138, (Polynomial.X : PS_138) ^ 4 ∣ e ∧
      ev_138 (zz_138 i (k + 1))
        = Polynomial.C (MvPolynomial.X (i, (0 : ℕ))) * Polynomial.X + e := by
  refine ⟨∑ j ∈ Finset.range k,
    ev_138 (aa_138 i (j + 1)) * ev_138 (q_138 (j + 1)) ^ (j + 1 + 1), ?_, ?_⟩
  · refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _
    have h1 : (Polynomial.X : PS_138) ^ ((j + 1 + 1) * (j + 1 + 1))
        ∣ ev_138 (q_138 (j + 1)) ^ (j + 1 + 1) := by
      have := pow_dvd_pow_of_dvd (ev_138_q_dvd (j + 1)) (j + 1 + 1)
      rwa [← pow_mul] at this
    exact dvd_trans (pow_dvd_pow (Polynomial.X : PS_138) (by nlinarith)) h1
  · have h0 : ev_138 (za_138 i) = 0 := by simp [hi]
    rw [zz_138, map_add, map_sum, h0, zero_add, Finset.sum_range_succ']
    simp only [map_mul, map_pow, ev_138_q_zero, ev_138_aa]
    ring

/-- **The `X²`-coefficient of `ev(G_{k+1})` is `a_{1,0}a_{2,0}`.**  Consequently `G_{k+1}` is not
in `(z₁, z₂)S`: `z_{1,k+1} z_{2,k+1}` retains a nonzero quadratic term in `z₃` after `z₁, z₂`
are killed. -/
theorem ev_138_G_succ_coeff_two (k : ℕ) :
    (ev_138 (G_138 (k + 1))).coeff 2 =
      MvPolynomial.X ((0 : Fin 3), (0 : ℕ)) * MvPolynomial.X ((1 : Fin 3), (0 : ℕ)) := by
  obtain ⟨e, he4, hU⟩ := ev_138_zz_succ (i := 0) (by decide) k
  obtain ⟨e', he4', hV⟩ := ev_138_zz_succ (i := 1) (by decide) k
  obtain ⟨d, rfl⟩ := he4
  obtain ⟨d', rfl⟩ := he4'
  set a : MvPolynomial (Fin 3 × ℕ) ℚ := MvPolynomial.X ((0 : Fin 3), (0 : ℕ)) with ha
  set b : MvPolynomial (Fin 3 × ℕ) ℚ := MvPolynomial.X ((1 : Fin 3), (0 : ℕ)) with hb
  have hG : ev_138 (G_138 (k + 1))
      = ev_138 (zz_138 0 (k + 1)) * ev_138 (zz_138 1 (k + 1)) := by
    simp [G_138, F_138]
  have hdvd : (Polynomial.X : PS_138) ^ 3 ∣
      ev_138 (G_138 (k + 1)) - Polynomial.C (a * b) * Polynomial.X ^ 2 := by
    refine ⟨Polynomial.C a * Polynomial.X ^ 2 * d' + Polynomial.C b * Polynomial.X ^ 2 * d +
      Polynomial.X ^ 5 * d * d', ?_⟩
    rw [hG, hU, hV, map_mul]
    ring
  have hc := (Polynomial.X_pow_dvd_iff.1 hdvd) 2 (by norm_num)
  rw [Polynomial.coeff_sub, sub_eq_zero] at hc
  rw [hc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp

theorem ev_138_G_succ_ne_zero (k : ℕ) : ev_138 (G_138 (k + 1)) ≠ 0 := by
  intro h
  have := ev_138_G_succ_coeff_two k
  rw [h] at this
  simp only [Polynomial.coeff_zero] at this
  exact mul_ne_zero (MvPolynomial.X_ne_zero ((0 : Fin 3), (0 : ℕ)))
    (MvPolynomial.X_ne_zero ((1 : Fin 3), (0 : ℕ))) this.symm

/-! ### The substitution `θ : S → S`, `z₁ ↦ 0` -/

noncomputable def thVar_138 : Var_138 → S_138
  | Sum.inl ij => X (Sum.inl ij)
  | Sum.inr i => if i = 0 then 0 else X (Sum.inr i)

/-- `θ : S → S` kills `z₁` and fixes every other variable. -/
noncomputable def th_138 : S_138 →ₐ[ℚ] S_138 := aeval thVar_138

@[simp] theorem th_138_za (i : Fin 3) :
    th_138 (za_138 i) = if i = 0 then 0 else za_138 i := by
  simp [th_138, za_138, thVar_138]

theorem th_138_mem_N {x : S_138} (hx : x ∈ N_138) : th_138 x ∈ N_138 := by
  have hle : Ideal.span (Set.range za_138) ≤ Ideal.comap (th_138 : S_138 →+* S_138) N_138 := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.coe_coe, th_138_za]
    split
    · exact N_138.zero_mem
    · exact za_138_mem_N i
  have hx' : x ∈ Ideal.span (Set.range za_138) := by rw [← N_138_eq_span]; exact hx
  exact hle hx'

theorem ev_138_comp_th_138 (x : S_138) : ev_138 (th_138 x) = ev_138 x := by
  have h : ev_138.comp th_138 = ev_138 := by
    refine MvPolynomial.algHom_ext fun v => ?_
    match v with
    | Sum.inl ij => simp [th_138, ev_138, thVar_138]
    | Sum.inr i =>
        by_cases hi : i = 0
        · subst hi; simp [th_138, ev_138, thVar_138, evVar_138]
        · simp [th_138, ev_138, thVar_138, hi]
  exact congrArg (fun f : S_138 →ₐ[ℚ] PS_138 => f x) h

theorem evalZ_138_comp_th_138 (x : S_138) : evalZ_138 (th_138 x) = evalZ_138 x := by
  have h : evalZ_138.comp th_138 = evalZ_138 := by
    refine MvPolynomial.algHom_ext fun v => ?_
    match v with
    | Sum.inl ij => simp [th_138, evalZ_138, thVar_138]
    | Sum.inr i =>
        by_cases hi : i = 0
        · subst hi; simp [th_138, evalZ_138, thVar_138]
        · simp [th_138, evalZ_138, thVar_138, hi]
  exact congrArg (fun f : S_138 →ₐ[ℚ] MvPolynomial (Fin 3 × ℕ) ℚ => f x) h

/-! ### The arithmetic core: `u·z₂ⁿ ∈ (z₁, G_{k+1})S` forces `u ∈ N` -/

/-- **The key non-membership.**  If `u · z₂ⁿ ∈ (z₁, G_{k+1})S` then `u ∈ N`.

Kill `z₁`: `θ(G_{k+1})` divides `z₂ⁿ·θ(u)`.  The `ev`-computation above says `θ(G_{k+1})` is not
divisible by `z₂` (its image under `ev`, which also kills `z₂`, is nonzero), and `z₂` is prime, so
`θ(G_{k+1}) ∣ θ(u)`; but `θ(G_{k+1}) ∈ N`, so `θ(u) ∈ N`, i.e. `u ∈ N`. -/
theorem mem_N_of_mul_za_pow_mem_138 {k n : ℕ} {u r w : S_138}
    (h : u * za_138 1 ^ n = za_138 0 * r + G_138 (k + 1) * w) : u ∈ N_138 := by
  have hth := congrArg th_138 h
  simp only [map_mul, map_add, map_pow, th_138_za] at hth
  norm_num at hth
  have hdvd : th_138 (G_138 (k + 1)) ∣ za_138 1 ^ n * th_138 u :=
    ⟨th_138 w, by rw [mul_comm (za_138 1 ^ n)]; exact hth⟩
  have hGne : th_138 (G_138 (k + 1)) ≠ 0 := fun hc =>
    ev_138_G_succ_ne_zero k (by rw [← ev_138_comp_th_138, hc, map_zero])
  have hz2p : Prime (za_138 1) := MvPolynomial.prime_X
  have hnf : ∀ ⦃d : S_138⦄, d ∣ th_138 (G_138 (k + 1)) → d ∣ za_138 1 ^ n → ¬ Prime d := by
    intro d hdG hdz hd
    have hassoc : Associated d (za_138 1) := hd.associated_of_dvd hz2p (hd.dvd_of_dvd_pow hdz)
    obtain ⟨y, hy⟩ := (hassoc.symm.dvd).trans hdG
    refine ev_138_G_succ_ne_zero k ?_
    rw [← ev_138_comp_th_138, hy, map_mul, ev_138_za]
    norm_num
  have hdvd' : th_138 (G_138 (k + 1)) ∣ th_138 u :=
    UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors
      (b := za_138 1 ^ n) hGne @hnf hdvd
  obtain ⟨c, hc⟩ := hdvd'
  have huN : th_138 u ∈ N_138 := by
    rw [hc]
    exact Ideal.mul_mem_right _ _ (th_138_mem_N (G_138_mem_N (k + 1)))
  refine evalZ_eq_zero_iff_138.1 ?_
  rw [← evalZ_138_comp_th_138]
  exact evalZ_eq_zero_iff_138.2 huN

/-! ### `C_k`-representations with unit `R`-part -/

/-- Every element of `M` lies in `J_k` for all large `k` (the `M ⊆ J_k` half of Lemma 1.3). -/
theorem mem_Jk_of_mem_M_138 {x : Bsub_138} (hx : x ∈ M_138) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → (x : L_138) ∈ Jk_138 k := by
  classical
  rw [M_138] at hx
  obtain ⟨β, hβ⟩ := Ideal.mem_span_range_iff_exists_fun.1 hx
  choose kk hkk using fun i : Fin 3 => mem_Bk_of_mem_Bsub_138 (β i).property
  refine ⟨Finset.univ.sup kk, fun k hk => ?_⟩
  have hL : ∑ i, ((β i : L_138) * algebraMap S_138 L_138 (za_138 i)) = (x : L_138) := by
    have h2 := congrArg (fun b : Bsub_138 => Bsub_138.subtype b) hβ
    simpa [zB_138] using h2
  have hb : ∀ i : Fin 3, (β i : L_138) ∈ Ck_138 k := fun i =>
    Bk_le_Ck_138 k (Bk_138_mono (le_trans (Finset.le_sup (Finset.mem_univ i)) hk) (hkk i))
  rw [← hL, Fin.sum_univ_three]
  exact Jk_add_138 (Jk_add_138 (Ck_mul_Jk_138 (hb 0) (za_mem_Jk_138 k 0))
    (Ck_mul_Jk_138 (hb 1) (za_mem_Jk_138 k 1))) (Ck_mul_Jk_138 (hb 2) (za_mem_Jk_138 k 2))

/-- **An element of `B ∖ M` has a `C_k`-representation whose `R`-part is a unit of `R`.**
Write `s = a/t + m` with `a, t ∉ N` and `m ∈ M` (`B = R + M`); the `J_k`-representation of `m`
has `R`-part in `N`, so the `R`-part of the resulting representation of `s` is `τa + r_m ∉ N`. -/
theorem exists_Ck_rep_notMem_N_138 {s : Bsub_138} (hs : s ∉ M_138) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∃ (ν : ℕ) (r w σ : S_138), σ ∉ N_138 ∧ r ∉ N_138 ∧
      algebraMap S_138 L_138 (q_138 k ^ ν * σ) * (s : L_138) =
        algebraMap S_138 L_138 (q_138 k ^ ν * r) +
          algebraMap S_138 L_138 (G_138 (k + 1) * w) := by
  obtain ⟨a, t, ht, ha, hm⟩ := exists_num_den_notMem_138 hs
  obtain ⟨k₀, hk₀⟩ := mem_Jk_of_mem_M_138 hm
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨μ, rm, wm, τ, hτ, hrm, hrep⟩ := hk₀ k hk
  have hmL : ((toB_138 t * s - toB_138 a : Bsub_138) : L_138)
      = algebraMap S_138 L_138 t * (s : L_138) - algebraMap S_138 L_138 a := rfl
  rw [hmL] at hrep
  refine ⟨μ, rm + τ * a, wm, τ * t, mul_notMem_N_138 hτ ht, ?_, ?_⟩
  · intro hcon
    have h1 : τ * a ∈ N_138 := by
      have := Ideal.sub_mem _ hcon hrm
      simpa using this
    exact (N_138_isPrime.mem_or_mem h1).elim hτ ha
  · simp only [map_mul, map_add, map_pow] at hrep ⊢
    linear_combination hrep

/-! ### `z₂ⁿ ∉ z₁A` -/

/-- **The key non-divisibility**: there is no `c ∈ B` and `s ∈ B ∖ M` with `s·z₂ⁿ = z₁·c`. -/
theorem zB_pow_not_dvd_138 {n : ℕ} {s c : Bsub_138} (hs : s ∉ M_138)
    (heq : s * zB_138 1 ^ n = zB_138 0 * c) : False := by
  obtain ⟨k₁, hk₁⟩ := exists_Ck_rep_notMem_N_138 hs
  obtain ⟨k₂, hk₂⟩ := mem_Bk_of_mem_Bsub_138 c.property
  set k := max k₁ k₂ with hkdef
  obtain ⟨ν, rs, ws, σ, hσ, hrs, hreps⟩ := hk₁ k (le_max_left _ _)
  obtain ⟨μ, rc, wc, τ, hτ, hrepc⟩ :=
    Bk_le_Ck_138 k (Bk_138_mono (le_max_right k₁ k₂) hk₂)
  have heqL : (s : L_138) * algebraMap S_138 L_138 (za_138 1) ^ n
      = algebraMap S_138 L_138 (za_138 0) * (c : L_138) := by
    have := congrArg (fun b : Bsub_138 => Bsub_138.subtype b) heq
    simpa [zB_138] using this
  -- clear denominators
  have hS : (q_138 k ^ ν * rs + G_138 (k + 1) * ws) * (q_138 k ^ μ * τ) * za_138 1 ^ n
      = za_138 0 * ((q_138 k ^ μ * rc + G_138 (k + 1) * wc) * (q_138 k ^ ν * σ)) := by
    refine IsFractionRing.injective S_138 L_138 ?_
    simp only [map_mul, map_add, map_pow] at hreps hrepc ⊢
    linear_combination (-(algebraMap S_138 L_138 (q_138 k) ^ μ * algebraMap S_138 L_138 τ *
        algebraMap S_138 L_138 (za_138 1) ^ n)) * hreps +
      (algebraMap S_138 L_138 (za_138 0) * algebraMap S_138 L_138 (q_138 k) ^ ν *
        algebraMap S_138 L_138 σ) * hrepc +
      (algebraMap S_138 L_138 (q_138 k) ^ (ν + μ) * algebraMap S_138 L_138 σ *
        algebraMap S_138 L_138 τ) * heqL
  have hdvd : G_138 (k + 1) ∣ q_138 k ^ (ν + μ) *
      (τ * rs * za_138 1 ^ n - σ * (za_138 0 * rc)) := by
    refine ⟨σ * (za_138 0 * wc) * q_138 k ^ ν - τ * ws * za_138 1 ^ n * q_138 k ^ μ, ?_⟩
    linear_combination hS
  obtain ⟨y, hy⟩ := G_dvd_of_dvd_q_pow_mul_138 hdvd
  have hmem : (τ * rs) * za_138 1 ^ n = za_138 0 * (σ * rc) + G_138 (k + 1) * y := by
    linear_combination hy
  exact mul_notMem_N_138 hτ hrs (mem_N_of_mul_za_pow_mem_138 hmem)

/-! ### `z₂ⁿ ∉ z₁A`, and the resulting prime chain -/

theorem zA_138_zero_ne_zero : zA_138 0 ≠ 0 := by
  intro h
  exact zA_not_dvd_138 (a := 1) (b := 0) (by decide) (by rw [h]; exact dvd_zero _)

/-- **`z₁` does not divide any power of `z₂` in `A`.**  Hence `z₂ ∉ √(z₁A)`, so `z₁A` is not
`𝔪`-primary. -/
theorem zA_zero_not_dvd_pow_138 (n : ℕ) : ¬ zA_138 0 ∣ zA_138 1 ^ n := by
  rintro ⟨u, hu⟩
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj (M := M_138.primeCompl) u
  refine zB_pow_not_dvd_138 (n := n) (s := s) (c := c) s.property ?_
  refine IsLocalization.injective (M := M_138.primeCompl) (Localization.AtPrime M_138)
    M_138.primeCompl_le_nonZeroDivisors ?_
  have h1 : algebraMap Bsub_138 (Localization.AtPrime M_138) (s : Bsub_138) * zA_138 1 ^ n
      = zA_138 0 * algebraMap Bsub_138 (Localization.AtPrime M_138) c := by
    rw [hu, ← hcs]; ring
  simpa [zA_138, map_mul, map_pow] using h1

/-- **`2 ≤ ringKrullDim R_138`.**  `z₂ ∉ √(z₁A)`, so some prime `P` contains `z₁` but not `z₂`;
since `z₁ ≠ 0` and `z₂ ∈ 𝔪`, the chain `(0) ⊊ P ⊊ 𝔪` has length two. -/
theorem R_138_two_le_ringKrullDim : 2 ≤ ringKrullDim R_138 := by
  have hrad : zA_138 1 ∉ (Ideal.span {zA_138 0}).radical := by
    rintro ⟨n, hn⟩
    exact zA_zero_not_dvd_pow_138 n (Ideal.mem_span_singleton.1 hn)
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hrad
  push Not at hrad
  obtain ⟨P, ⟨hle, hPp⟩, hz2⟩ := hrad
  have hz1P : zA_138 0 ∈ P := hle (Ideal.mem_span_singleton_self _)
  have hz2m : zA_138 1 ∈ IsLocalRing.maximalIdeal R_138 := by
    rw [R_138_maximalIdeal_eq]
    exact Ideal.subset_span ⟨1, rfl⟩
  have hbot : (⊥ : Ideal (Localization.AtPrime M_138)) < P :=
    lt_of_le_of_ne bot_le fun h => zA_138_zero_ne_zero (by
      have : zA_138 0 ∈ (⊥ : Ideal (Localization.AtPrime M_138)) := by rw [h]; exact hz1P
      simpa using this)
  have htop : P < IsLocalRing.maximalIdeal (Localization.AtPrime M_138) :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hPp.ne_top) fun h => hz2 (by rw [h]; exact hz2m)
  have hbotP : (⊥ : Ideal (Localization.AtPrime M_138)).IsPrime := by infer_instance
  have hser : (2 : ℕ) ≤ Order.krullDim (PrimeSpectrum (Localization.AtPrime M_138)) := by
    have h := Order.LTSeries.length_le_krullDim
      (α := PrimeSpectrum (Localization.AtPrime M_138))
      { length := 2
        toFun := ![⟨⊥, hbotP⟩, ⟨P, hPp⟩,
          ⟨IsLocalRing.maximalIdeal (Localization.AtPrime M_138),
            (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩]
        step := fun i => by
          fin_cases i
          · exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).1 hbot
          · exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).1 htop }
    simpa using h
  have hEq : ringKrullDim R_138
      = Order.krullDim (PrimeSpectrum (Localization.AtPrime M_138)) := rfl
  rw [hEq]
  exact_mod_cast hser

end DartLean
