module

public import DartLean.Slop.Rings.R_138.Def
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # `RING_000138` has embedding dimension `≥ 2`

Nishimura's `A = B_M` has `𝔪 = (z₁,z₂,z₃)A` with `dim_K 𝔪/𝔪² = 3`; we prove the (much weaker,
but already decisive) statement that **no `S`-linear form `∑ cᵢ zᵢ` with some `cᵢ ∉ N` lies in
`M²`**.  Consequences: `𝔪` is not principal, so `A` is not a DVR, so — `A` being a Noetherian
local domain — `A` is neither a valuation (uniserial) domain nor a principal ideal domain.

This bypasses Nishimura's Theorem 1.4 entirely: it needs only the `Cₖ`-normal-form machinery
already developed for Lemma 1.3 in `MaximalIdeal.lean`.

The argument.  If `∑ cᵢ zᵢ ∈ M²` then, putting every coefficient into a common `C_k`, one gets
`q_k^ν · s · (∑ cᵢ zᵢ) = q_k^ν · r + G_{k+1} · w` with `s ∉ N` and — this is the new
ingredient — `r ∈ N²`.  Since `G_{k+1}` and `q_k` have no common prime factor
(`no_common_prime_138`), `G_{k+1}` divides `s · (∑ cᵢ zᵢ) − r`; and `G_{k+1} = z_{1,k+1}
z_{2,k+1} ∈ N²`, so `s · (∑ cᵢ zᵢ) ∈ N²`.  That is impossible: applying `∂/∂zᵢ` and then
`z ↦ 0` sends `N²` to `0` but sends `s · ∑ cⱼ zⱼ` to `evalZ s · evalZ cᵢ ≠ 0`. -/

/-! ### `N²` and the linear part -/

/-- `∂/∂zᵢ` maps `N²` into `N`. -/
theorem pderiv_mem_N_of_mem_Nsq {i : Fin 3} {f : S_138} (hf : f ∈ N_138 ^ 2) :
    pderiv (Sum.inr i) f ∈ N_138 := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf (fun g hg h hh => ?_) (fun x y hx hy => ?_)
  · rw [pderiv_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hh) (Ideal.mul_mem_right _ _ hg)
  · rw [map_add]; exact Ideal.add_mem _ hx hy

theorem evalZ_eq_zero_iff_138 {f : S_138} : evalZ_138 f = 0 ↔ f ∈ N_138 := Iff.rfl

/-- The "linear part" functional `f ↦ (∂f/∂zᵢ)|_{z=0}` kills `N²`. -/
theorem linPart_eq_zero_of_mem_Nsq {i : Fin 3} {f : S_138} (hf : f ∈ N_138 ^ 2) :
    evalZ_138 (pderiv (Sum.inr i) f) = 0 :=
  evalZ_eq_zero_iff_138.2 (pderiv_mem_N_of_mem_Nsq hf)

/-- `G_k = z_{1k} z_{2k}` lies in `N²`. -/
theorem G_138_mem_Nsq (k : ℕ) : G_138 k ∈ N_138 ^ 2 := by
  rw [G_138, F_138, pow_two]
  exact Ideal.mul_mem_mul (zz_138_mem_N 0 k) (zz_138_mem_N 1 k)

/-- **`G_{k+1}` and `q_{k+1}` are relatively prime** (a restatement of `no_common_prime_138`). -/
theorem G_dvd_of_dvd_q_pow_mul_138 {k ν : ℕ} {a : S_138} (h : G_138 (k + 1) ∣ q_138 k ^ ν * a) :
    G_138 (k + 1) ∣ a := by
  refine UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors
    (G_138_succ_ne_zero k) (fun {d} hdG hdq hd => ?_) h
  have hqk : d ∣ q_138 k := hd.dvd_of_dvd_pow hdq
  have hSk : d ∈ Sk_138 k := Sk_138_mono (Nat.sub_le k 1) (mem_Sk_of_prime_dvd_q_138 hd hqk)
  exact no_common_prime_138 k hd hqk (dvd_G_of_dvd_G_succ_138 hSk hdG)

/-! ### `J²_k`: the `N²`-refinement of `C_k` -/

/-- `J²_k = {x : ∃ ν r w s, s ∉ N, r ∈ N², q_k^ν s x = q_k^ν r + G_{k+1} w}`, the analogue of
`Jk_138` whose `R`-part lies in `N²` rather than in `N`.  It is a `C_k`-submodule of `Q(R)`
containing every product `z_i z_j`, but no linear form `∑ cᵢ zᵢ` with some `cᵢ ∉ N`. -/
def Jk2_138 (k : ℕ) : AddSubmonoid L_138 where
  carrier := {x : L_138 | ∃ (ν : ℕ) (r w s : S_138), s ∉ N_138 ∧ r ∈ N_138 ^ 2 ∧
      algebraMap S_138 L_138 (q_138 k ^ ν * s) * x =
        algebraMap S_138 L_138 (q_138 k ^ ν * r) + algebraMap S_138 L_138 (G_138 (k + 1) * w)}
  zero_mem' := ⟨0, 0, 0, 1, one_notMem_N_138, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro x y ⟨ν, r, w, s, hs, hr, hx⟩ ⟨μ, r', w', s', hs', hr', hy⟩
    refine ⟨ν + μ, s' * r + s * r', s' * q_138 k ^ μ * w + s * q_138 k ^ ν * w', s * s',
      mul_notMem_N_138 hs hs',
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hr) (Ideal.mul_mem_left _ _ hr'), ?_⟩
    simp only [map_mul, map_pow, map_add, pow_add] at hx hy ⊢
    linear_combination (algebraMap S_138 L_138 (q_138 k) ^ μ * algebraMap S_138 L_138 s') * hx +
      (algebraMap S_138 L_138 (q_138 k) ^ ν * algebraMap S_138 L_138 s) * hy

theorem mem_Jk2_138 {k : ℕ} {x : L_138} :
    x ∈ Jk2_138 k ↔ ∃ (ν : ℕ) (r w s : S_138), s ∉ N_138 ∧ r ∈ N_138 ^ 2 ∧
      algebraMap S_138 L_138 (q_138 k ^ ν * s) * x =
        algebraMap S_138 L_138 (q_138 k ^ ν * r) + algebraMap S_138 L_138 (G_138 (k + 1) * w) :=
  Iff.rfl

theorem Ck_mul_Jk2_138 {k : ℕ} {x y : L_138} (hx : x ∈ Ck_138 k) (hy : y ∈ Jk2_138 k) :
    x * y ∈ Jk2_138 k := by
  obtain ⟨ν, r, w, s, hs, hx⟩ := hx
  obtain ⟨μ, r', w', s', hs', hr', hy⟩ := hy
  refine ⟨ν + μ, r * r', q_138 k ^ ν * r * w' + q_138 k ^ μ * r' * w + G_138 (k + 1) * w * w',
    s * s', mul_notMem_N_138 hs hs', Ideal.mul_mem_left _ _ hr', ?_⟩
  simp only [map_mul, map_pow, map_add, pow_add] at hx hy ⊢
  linear_combination (algebraMap S_138 L_138 (q_138 k) ^ μ * algebraMap S_138 L_138 s' * y) * hx +
    (algebraMap S_138 L_138 (q_138 k) ^ ν * algebraMap S_138 L_138 r +
      algebraMap S_138 L_138 (G_138 (k + 1)) * algebraMap S_138 L_138 w) * hy

theorem za_mul_za_mem_Jk2_138 (k : ℕ) (i j : Fin 3) :
    algebraMap S_138 L_138 (za_138 i * za_138 j) ∈ Jk2_138 k :=
  ⟨0, za_138 i * za_138 j, 0, 1, one_notMem_N_138,
    (pow_two N_138) ▸ Ideal.mul_mem_mul (za_138_mem_N i) (za_138_mem_N j), by simp⟩

/-! ### No linear form lies in `J²_k` -/

/-- **The core computation.**  A linear form `∑ cⱼ zⱼ` with some `cᵢ ∉ N` is not in `J²_k`. -/
theorem linform_notMem_Jk2_138 {k : ℕ} (c : Fin 3 → S_138) (i : Fin 3) (hc : c i ∉ N_138) :
    algebraMap S_138 L_138 (∑ j, c j * za_138 j) ∉ Jk2_138 k := by
  classical
  rintro ⟨ν, r, w, s, hs, hr, h⟩
  set l : S_138 := ∑ j, c j * za_138 j with hl
  have h' : q_138 k ^ ν * s * l = q_138 k ^ ν * r + G_138 (k + 1) * w := by
    refine IsFractionRing.injective S_138 L_138 ?_
    simpa [map_mul, map_add] using h
  have hdvd : G_138 (k + 1) ∣ q_138 k ^ ν * (s * l - r) := ⟨w, by linear_combination h'⟩
  obtain ⟨u, hu⟩ := G_dvd_of_dvd_q_pow_mul_138 hdvd
  have hsq : s * l - r ∈ N_138 ^ 2 := hu ▸ Ideal.mul_mem_right _ _ (G_138_mem_Nsq (k + 1))
  have hsl : s * l ∈ N_138 ^ 2 := by
    have := Ideal.add_mem _ hsq hr
    simpa using this
  have hlN : evalZ_138 l = 0 := evalZ_eq_zero_iff_138.2
    (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (za_138_mem_N j))
  have hpd : ∀ j : Fin 3, evalZ_138 (pderiv (Sum.inr i) (c j * za_138 j))
      = if j = i then evalZ_138 (c j) else 0 := by
    intro j
    rw [pderiv_mul, map_add, map_mul, map_mul, za_138, evalZ_138_inr, mul_zero, zero_add]
    by_cases hji : j = i
    · subst hji; rw [pderiv_X_self, map_one, mul_one]; simp
    · rw [pderiv_X_of_ne (by simpa using hji), map_zero, mul_zero]; simp [hji]
  have hlin : evalZ_138 (pderiv (Sum.inr i) l) = evalZ_138 (c i) := by
    rw [hl, map_sum, map_sum, Finset.sum_congr rfl fun j _ => hpd j]
    simp
  have h0 : evalZ_138 (pderiv (Sum.inr i) (s * l)) = 0 := linPart_eq_zero_of_mem_Nsq hsl
  rw [pderiv_mul, map_add, map_mul, map_mul, hlN, mul_zero, zero_add, hlin] at h0
  rcases mul_eq_zero.1 h0 with h2 | h2
  · exact hs (evalZ_eq_zero_iff_138.1 h2)
  · exact hc (evalZ_eq_zero_iff_138.1 h2)

/-! ### `M²` lands in `J²_k` -/

theorem Msq_eq_span_138 : M_138 ^ 2 =
    Ideal.span (Set.range fun p : Fin 3 × Fin 3 => zB_138 p.1 * zB_138 p.2) := by
  rw [pow_two, M_138, Ideal.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
    exact ⟨(i, j), rfl⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩

theorem mem_Jk2_of_mem_Msq_138 {x : Bsub_138} (hx : x ∈ M_138 ^ 2) :
    ∃ k, (x : L_138) ∈ Jk2_138 k := by
  classical
  rw [Msq_eq_span_138] at hx
  obtain ⟨β, hβ⟩ := Ideal.mem_span_range_iff_exists_fun.1 hx
  choose kk hkk using fun p : Fin 3 × Fin 3 => mem_Bk_of_mem_Bsub_138 (β p).property
  refine ⟨Finset.univ.sup kk, ?_⟩
  have hL : ∑ p : Fin 3 × Fin 3, ((β p : L_138) *
      algebraMap S_138 L_138 (za_138 p.1 * za_138 p.2)) = (x : L_138) := by
    have h2 := congrArg (fun b : Bsub_138 => Bsub_138.subtype b) hβ
    simpa [zB_138] using h2
  rw [← hL]
  refine AddSubmonoid.sum_mem _ fun p _ => ?_
  refine Ck_mul_Jk2_138 ?_ (za_mul_za_mem_Jk2_138 _ p.1 p.2)
  exact Bk_le_Ck_138 _ (Bk_138_mono (Finset.le_sup (Finset.mem_univ p)) (hkk p))

/-! ### No linear form lies in `M²` -/

theorem mem_M_of_coe_mem_Mset_138 {x : Bsub_138} (h : (x : L_138) ∈ Mset_138) : x ∈ M_138 := by
  obtain ⟨h1, h2⟩ := h
  exact (Subtype.ext rfl : (⟨(x : L_138), h1⟩ : Bsub_138) = x) ▸ h2

theorem coe_mem_Mset_of_mem_M_138 {x : Bsub_138} (h : x ∈ M_138) : (x : L_138) ∈ Mset_138 :=
  ⟨x.property, (Subtype.ext rfl : (⟨(x : L_138), x.property⟩ : Bsub_138) = x) ▸ h⟩

theorem toB_za_138 (j : Fin 3) : toB_138 (za_138 j) = zB_138 j := rfl

/-- **`RING_000138`, embedding dimension `≥ 2`**: an `S`-linear form in `z₁, z₂, z₃` with some
coefficient outside `N` does not lie in `M²`. -/
theorem linform_notMem_Msq_138 (c : Fin 3 → S_138) (i : Fin 3) (hc : c i ∉ N_138) :
    toB_138 (∑ j, c j * za_138 j) ∉ M_138 ^ 2 := by
  intro h
  obtain ⟨k, hk⟩ := mem_Jk2_of_mem_Msq_138 h
  exact linform_notMem_Jk2_138 c i hc hk

/-- The two-term form of `linform_notMem_Msq_138`. -/
theorem linform2_notMem_Msq_138 {a b : Fin 3} (hab : a ≠ b) (ca cb : S_138) (hcb : cb ∉ N_138) :
    toB_138 ca * zB_138 a + toB_138 cb * zB_138 b ∉ M_138 ^ 2 := by
  classical
  intro hmem
  refine linform_notMem_Msq_138 (fun j => if j = a then ca else if j = b then cb else 0) b
    (by simpa [Ne.symm hab] using hcb) ?_
  have he : toB_138 (∑ j, (if j = a then ca else if j = b then cb else 0) * za_138 j)
      = toB_138 ca * zB_138 a + toB_138 cb * zB_138 b := by
    rw [map_sum]
    simp only [map_mul, toB_za_138]
    fin_cases a <;> fin_cases b <;> simp_all [Fin.sum_univ_three] <;> ring
  rw [he]
  exact hmem

/-! ### `B = R + M`: numerator/denominator normal form modulo `M` -/

/-- `t ∉ N` becomes a unit in `B`. -/
theorem toB_isUnit_138 {t : S_138} (ht : t ∉ N_138) : IsUnit (toB_138 t) := by
  have ht0 : algebraMap S_138 L_138 t ≠ 0 := algebraMap_ne_zero_of_notMem_N_138 ht
  refine isUnit_iff_exists_inv.2 ⟨⟨(algebraMap S_138 L_138 t)⁻¹,
    Rsub_le_Bsub_138 (inv_algebraMap_mem_Rsub_138 ht)⟩, Subtype.ext ?_⟩
  change algebraMap S_138 L_138 t * (algebraMap S_138 L_138 t)⁻¹ = 1
  field_simp

/-- Every `b ∈ B` is, up to a denominator `t ∉ N`, congruent mod `M` to an element of `S`. -/
theorem exists_num_den_138 (b : Bsub_138) :
    ∃ a t : S_138, t ∉ N_138 ∧ toB_138 t * b - toB_138 a ∈ M_138 := by
  obtain ⟨r, hr, hbr⟩ := exists_rsub_of_mem_Bsub_138 b.property
  obtain ⟨a, t, ht, rfl⟩ := hr
  have ht0 : algebraMap S_138 L_138 t ≠ 0 := algebraMap_ne_zero_of_notMem_N_138 ht
  refine ⟨a, t, ht, mem_M_of_coe_mem_Mset_138 ?_⟩
  have hmem := Mset_mul_left_138 (algebraMap_mem_Bsub_138 t) hbr
  have he : algebraMap S_138 L_138 t * ((b : L_138) -
      algebraMap S_138 L_138 a * (algebraMap S_138 L_138 t)⁻¹)
      = ((toB_138 t * b - toB_138 a : Bsub_138) : L_138) := by
    change _ = algebraMap S_138 L_138 t * (b : L_138) - algebraMap S_138 L_138 a
    field_simp
  exact he ▸ hmem

/-- If moreover `b ∉ M`, the numerator can be taken outside `N`. -/
theorem exists_num_den_notMem_138 {b : Bsub_138} (hb : b ∉ M_138) :
    ∃ a t : S_138, t ∉ N_138 ∧ a ∉ N_138 ∧ toB_138 t * b - toB_138 a ∈ M_138 := by
  obtain ⟨a, t, ht, hm⟩ := exists_num_den_138 b
  refine ⟨a, t, ht, fun haN => hb ?_, hm⟩
  -- `toB t * b = (toB t * b - toB a) + toB a ∈ M`, and `toB t` is a unit mod `M`
  have h1 : toB_138 t * b ∈ M_138 := by
    have := Ideal.add_mem _ hm (mem_M_of_mem_N_138 haN)
    simpa using this
  rcases M_138_isMaximal.isPrime.mem_or_mem h1 with h2 | h2
  · exact absurd (Ideal.eq_top_of_isUnit_mem _ h2 (toB_isUnit_138 ht)) M_138_isMaximal.ne_top
  · exact h2

/-! ### No `z_a` divides `z_b` -/

/-- **The key non-divisibility, in `B`.**  For `a ≠ b` there is no `c ∈ B` and `s ∈ B ∖ M`
with `s · z_b = z_a · c`; equivalently, `z_a ∤ z_b` in `A = B_M`. -/
theorem zB_not_dvd_138 {a b : Fin 3} (hab : a ≠ b) {s c : Bsub_138} (hs : s ∉ M_138)
    (heq : s * zB_138 b = zB_138 a * c) : False := by
  obtain ⟨a1, t1, ht1, ha1, hm1⟩ := exists_num_den_notMem_138 hs
  obtain ⟨a2, t2, ht2, hm2⟩ := exists_num_den_138 c
  refine linform2_notMem_Msq_138 hab (-(a2 * t1)) (a1 * t2) (mul_notMem_N_138 ha1 ht2) ?_
  have key : toB_138 (-(a2 * t1)) * zB_138 a + toB_138 (a1 * t2) * zB_138 b
      = (toB_138 t2 * c - toB_138 a2) * (toB_138 t1 * zB_138 a)
        - (toB_138 t1 * s - toB_138 a1) * (toB_138 t2 * zB_138 b) := by
    simp only [map_mul, map_neg]
    linear_combination (toB_138 t1 * toB_138 t2) * heq
  rw [key, pow_two]
  exact Ideal.sub_mem _
    (Ideal.mul_mem_mul hm2 (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)))
    (Ideal.mul_mem_mul hm1 (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b, rfl⟩)))

/-- `z_i`, as an element of `A = B_M`. -/
noncomputable def zA_138 (i : Fin 3) : Localization.AtPrime M_138 :=
  algebraMap Bsub_138 (Localization.AtPrime M_138) (zB_138 i)

/-- **`RING_000138` is not a valuation domain**: for `a ≠ b`, `z_a` does not divide `z_b`
in `A`.  (Nishimura's `A` has `dim_K 𝔪/𝔪² = 3`; this is the part of that fact that
`linform_notMem_Msq_138` supplies.) -/
theorem zA_not_dvd_138 {a b : Fin 3} (hab : a ≠ b) : ¬ zA_138 a ∣ zA_138 b := by
  rintro ⟨u, hu⟩
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj (M := M_138.primeCompl) u
  refine zB_not_dvd_138 hab (s := s) (c := c) s.property ?_
  refine IsLocalization.injective (M := M_138.primeCompl) (Localization.AtPrime M_138)
    M_138.primeCompl_le_nonZeroDivisors ?_
  have h1 : (algebraMap Bsub_138 (Localization.AtPrime M_138)) (zB_138 b) *
      algebraMap Bsub_138 (Localization.AtPrime M_138) (s : Bsub_138)
      = algebraMap Bsub_138 (Localization.AtPrime M_138) (zB_138 a) *
        algebraMap Bsub_138 (Localization.AtPrime M_138) c := by
    rw [← hcs, ← mul_assoc]
    exact congrArg (· * algebraMap Bsub_138 (Localization.AtPrime M_138) (s : Bsub_138))
      (by simpa [zA_138] using hu)
  simpa [mul_comm] using h1

end DartLean
