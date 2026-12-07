module

public import DartLean.Slop.BiToeplitz.TopGerm

@[expose] public section

/-! # The bi-Toeplitz model: small elements of `Q` are regular

Part of the proof that the bi-Toeplitz ring `Q` is von Neumann regular (sources:
`mp5_p46_pass2/lead3/notes.txt` §3, the ideal `𝒥` of finite-rank "bottom" and "top" operators).

For `S ≠ 0` with `N = deg S` we use two dual systems in each block `V_k`:

* bottom: vectors `tⁱ` (`RegQ.botι`), functionals `μ_{χ/S · hS S j}` (`RegQ.botπ`);
* top: vectors `χ/S · hS S i` (`RegQ.topι`), functionals `μ_{tʲ}` (`RegQ.topπ`);

(`hS S j = ⌊S/t^(j+1)⌋`, `RegQ.hornerS`).  Eventually both pairings are the identity and the
cross pairings vanish (`RegQ.botπ_botι`, `RegQ.topπ_topι`, `RegQ.botπ_toV_div`,
`RegQ.topπ_botι`), so `T ↦ ι ∘ T ∘ π` (`RegQ.ρB`, `RegQ.ρT`) are eventually multiplicative and
mutually orthogonal, and their values lie in `Q` (they are eventually sums of
`m_p (1 - m_t D_t) D_S m_{t h}` and `m_{t w} D_S (1 - D_t m_t) m_{tʲ}`).

* `RegQ.exists_decomp` — every small `y ∈ Q` is eventually `ρB S T₁ + ρT S T₂` (via the
  decomposition `y = Π_b y + (1 - Π_b) y Π_t` for the coordinate projections of `S₀ = tⁿ` and the
  top germ of `y`);
* `RegQ.exists_inner_of_small` — hence every small `y ∈ Q` has `x ∈ Q` with `y x y - y`
  finitely supported (`End_K (K^N)` is von Neumann regular).
-/

open Polynomial Filter

namespace DartLean

namespace BiToeplitz

namespace RegQ

variable {K : Type*} [Field K]

/-! ### Polynomial helpers -/

theorem coeff_mod_X_pow {q : K[X]} {n m : ℕ} (hm : m < n) : (q % X ^ n).coeff m = q.coeff m := by
  have e := EuclideanDomain.div_add_mod q (X ^ n)
  conv_rhs => rw [← e]
  rw [coeff_add, coeff_X_pow_mul', ite_eq_right (by omega), zero_add]

theorem pairS_X_pow (q : K[X]) {n : ℕ} (hn : 0 < n) : pairS (X ^ n) q = q.coeff (n - 1) := by
  rw [pairS_apply, natDegree_X_pow, leadingCoeff_X_pow, inv_one, mul_one,
    coeff_mod_X_pow (by omega)]

theorem hornerS_X_pow {n i : ℕ} (hi : i < n) : hornerS (X ^ n : K[X]) i = X ^ (n - 1 - i) := by
  rw [hornerS, show n = (i + 1) + (n - 1 - i) by omega, pow_add,
    mul_div_cancel_left₀ _ (pow_ne_zero _ X_ne_zero)]
  congr 1; omega

theorem pairS_X_pow_horner_mul {n i : ℕ} (hi : i < n) (p : K[X]) :
    pairS (X ^ n) (hornerS (X ^ n) i * p) = p.coeff i := by
  rw [hornerS_X_pow hi, pairS_X_pow _ (by omega), coeff_X_pow_mul', ite_eq_left (by omega)]
  congr 1; omega

theorem pairS_hornerS_mul {S p : K[X]} {j : ℕ} (hp : p.degree < S.degree)
    (hj : j < S.natDegree) : pairS S (hornerS S j * p) = p.coeff j := by
  have hpN : p.natDegree < S.natDegree := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simpa using hj.trans_le' (Nat.zero_le _) |>.trans_le le_rfl
    exact natDegree_lt_natDegree hp0 hp
  conv_lhs => rw [as_sum_range' p _ hpN]
  simp only [Finset.mul_sum, map_sum, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul,
    mul_smul_comm, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [mul_comm (hornerS S j), pairS_X_pow_mul_hornerS hj hj, ite_eq_left rfl, mul_one]
  · intro b hb hbj
    rw [mul_comm (hornerS S j), pairS_X_pow_mul_hornerS (Finset.mem_range.1 hb) hj,
      ite_eq_right hbj, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hj) h

theorem toPoly_single {m : ℕ} (j : Fin m) : toPoly (Pi.single j 1 : V K m) = X ^ (j : ℕ) := by
  rw [toPoly_eq_iff (by rw [degree_X_pow]; exact_mod_cast j.isLt)]
  funext i
  rw [ofPoly_apply, coeff_X_pow, Pi.single_apply]
  simp [Fin.val_inj]

/-! ### The two dual systems -/

section Systems

variable (C : ChiData K)

/-- Bottom functionals `(μ_{χ/S · hS S j})_{j < m}`. -/
noncomputable def botπ (S : K[X]) (m k : ℕ) : V K k →ₗ[K] (Fin m → K) :=
  LinearMap.pi fun j => C.μ k (C.χ k / S * hornerS S j)

/-- Bottom vectors: `v ↦ ∑ vᵢ tⁱ`. -/
noncomputable def botι (m k : ℕ) : (Fin m → K) →ₗ[K] V K k := C.toV k ∘ₗ toPoly

/-- `v ↦ ∑ⱼ vⱼ · hS S j`. -/
noncomputable def hornerLin (S : K[X]) (m : ℕ) : (Fin m → K) →ₗ[K] K[X] :=
  ∑ j : Fin m, (LinearMap.proj j).smulRight (hornerS S j)

theorem hornerLin_apply (S : K[X]) (m : ℕ) (v : Fin m → K) :
    hornerLin S m v = ∑ j, v j • hornerS S j := by
  simp [hornerLin]

/-- Top vectors: `v ↦ χ/S · ∑ⱼ vⱼ hS S j`. -/
noncomputable def topι (S : K[X]) (m k : ℕ) : (Fin m → K) →ₗ[K] V K k :=
  C.toV k ∘ₗ LinearMap.mulLeft K (C.χ k / S) ∘ₗ hornerLin S m

theorem topι_apply (S : K[X]) (m k : ℕ) (v : Fin m → K) :
    topι C S m k v = C.toV k (C.χ k / S * hornerLin S m v) := rfl

/-- Top functionals `(μ_{tʲ})_{j < m}`. -/
noncomputable def topπ (m k : ℕ) : V K k →ₗ[K] (Fin m → K) :=
  LinearMap.pi fun j => C.μ k (X ^ (j : ℕ))

theorem botπ_apply (S : K[X]) (m k : ℕ) (f : V K k) (j : Fin m) :
    botπ C S m k f j = C.μ k (C.χ k / S * hornerS S j) f := rfl

theorem topπ_apply (m k : ℕ) (f : V K k) (j : Fin m) :
    topπ C m k f j = C.μ k (X ^ (j : ℕ)) f := rfl

theorem botι_apply (m k : ℕ) (v : Fin m → K) : botι C m k v = C.toV k (toPoly v) := rfl

theorem botπ_botι {S : K[X]} {k : ℕ} (hS : S ∣ C.χ k) (v : Fin S.natDegree → K) :
    botπ C S S.natDegree k (botι C S.natDegree k v) = v := by
  have hS0 : S ≠ 0 := by rintro rfl; exact C.χ_ne_zero k (by simpa using hS)
  funext j
  rw [botπ_apply, botι_apply, μ_div_mul_toV C hS, pairS_hornerS_mul
    (by rw [degree_eq_natDegree hS0]; exact degree_toPoly_lt v) j.isLt, coeff_toPoly]

theorem topπ_topι {S : K[X]} {k : ℕ} (hS : S ∣ C.χ k) (v : Fin S.natDegree → K) :
    topπ C S.natDegree k (topι C S S.natDegree k v) = v := by
  funext j
  rw [topπ_apply, topι_apply, ChiData.μ_toV, mul_left_comm, res_div_mul C hS, hornerLin_apply,
    Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [pairS_X_pow_mul_hornerS j.isLt j.isLt, ite_eq_left rfl, mul_one]
  · intro b _ hbj
    rw [pairS_X_pow_mul_hornerS j.isLt b.isLt, ite_eq_right (fun h => hbj (Fin.ext h).symm), mul_zero]
  · simp

theorem botπ_toV_div {S S' : K[X]} {m k : ℕ} (h : S * S' ∣ C.χ k) (u : K[X]) :
    botπ C S m k (C.toV k (C.χ k / S' * u)) = 0 := by
  have hS : S ∣ C.χ k := (dvd_mul_right S S').trans h
  have hS' : S' ≠ 0 := by rintro rfl; exact C.χ_ne_zero k (by simpa using h)
  obtain ⟨c, hc⟩ := h
  funext j
  rw [botπ_apply, μ_div_mul_toV C hS, Pi.zero_apply, hc,
    show S * S' * c = S' * (S * c) by ring, mul_div_cancel_left₀ _ hS',
    pairS_eq_of_dvd_sub (q := 0) ⟨hornerS S j * c * u, by ring⟩, map_zero]

theorem topπ_botι {m m' k : ℕ} (h : m + m' < k) (v : Fin m' → K) :
    topπ C m k (botι C m' k v) = 0 := by
  funext j
  rw [topπ_apply, botι_apply, ChiData.μ_toV, Pi.zero_apply]
  have hd : (X ^ (j : ℕ) * toPoly v).degree < ((k - 1 : ℕ) : WithBot ℕ) := by
    rcases eq_or_ne (toPoly v) 0 with h0 | h0
    · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
    have h1 : (toPoly v).natDegree < m' := (natDegree_lt_iff_degree_lt h0).2 (degree_toPoly_lt v)
    refine degree_le_natDegree.trans_lt ?_
    have := natDegree_mul_le (p := (X : K[X]) ^ (j : ℕ)) (q := toPoly v)
    rw [natDegree_X_pow] at this
    exact_mod_cast (by have := j.isLt; omega)
  rw [C.res_of_degree_lt (hd.trans_le (by exact_mod_cast (by omega : k - 1 ≤ k))),
    coeff_eq_zero_of_degree_lt hd]

/-- The bottom realization `T ↦ ι ∘ T ∘ π`. -/
noncomputable def ρB (S : K[X]) (T : Module.End K (Fin S.natDegree → K)) : B K :=
  fun k => botι C S.natDegree k ∘ₗ T ∘ₗ botπ C S S.natDegree k

/-- The top realization `T ↦ ι ∘ T ∘ π`. -/
noncomputable def ρT (S : K[X]) (T : Module.End K (Fin S.natDegree → K)) : B K :=
  fun k => topι C S S.natDegree k ∘ₗ T ∘ₗ topπ C S.natDegree k

/-- **Eventual regularity transfer**: inner inverses of `T₁`, `T₂` give an inner inverse of
`ρB T₁ + ρT T₂`. -/
theorem eventually_ρ_inner {S : K[X]} (hS0 : S ≠ 0)
    {T₁ T₂ X₁ X₂ : Module.End K (Fin S.natDegree → K)} (h₁ : T₁ * X₁ * T₁ = T₁)
    (h₂ : T₂ * X₂ * T₂ = T₂) :
    ∀ᶠ k in atTop, ((ρB C S T₁ + ρT C S T₂) * (ρB C S X₁ + ρT C S X₂) *
      (ρB C S T₁ + ρT C S T₂)) k = (ρB C S T₁ + ρT C S T₂) k := by
  filter_upwards [eventually_dvd C (mul_ne_zero hS0 hS0),
    eventually_gt_atTop (S.natDegree + S.natDegree)] with k hk hk2
  have hS : S ∣ C.χ k := (dvd_mul_right S S).trans hk
  have hab := botπ_botι C hS
  have hcd := topπ_topι C hS
  have had : ∀ v, botπ C S S.natDegree k (topι C S S.natDegree k v) = 0 := fun v =>
    botπ_toV_div C hk _
  have hcb := topπ_botι C (m := S.natDegree) (m' := S.natDegree) hk2
  have h₁' : ∀ v, T₁ (X₁ (T₁ v)) = T₁ v := fun v => by
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun h₁ v
  have h₂' : ∀ v, T₂ (X₂ (T₂ v)) = T₂ v := fun v => by
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun h₂ v
  refine LinearMap.ext fun f => ?_
  simp only [Pi.mul_apply, Pi.add_apply, mul_apply_eq_comp, LinearMap.add_apply, ρB, ρT,
    LinearMap.comp_apply, map_add, hab, hcd, had, hcb, map_zero, add_zero, zero_add, h₁', h₂']

/-! ### `P = 1 - m_t D_t` and `E = 1 - D_t m_t` as rank-one operators -/

theorem toPoly_one_sub_m_D_apply (g : K[X]) (k : ℕ) (f : V K k) :
    toPoly (((1 : B K) - C.mFam g * DFam g) k f) = toPoly f % g := by
  have hdeg : (g * (toPoly f / g)).degree < k :=
    (degree_mul_div_le _ _).trans_lt (degree_toPoly_lt f)
  simp only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, LinearMap.sub_apply, one_apply_eq_self,
    mul_apply_eq_comp, map_sub, ChiData.mFam_apply, DFam_apply]
  rw [C.toPoly_m_of_degree_lt (by rwa [toPoly_D]), toPoly_D]
  have := EuclideanDomain.div_add_mod (toPoly f) g
  linear_combination (-1 : K[X]) * this

theorem P_apply {k : ℕ} (hX : X ∣ C.χ k) (hk : 0 < k) (f : V K k) :
    ((1 : B K) - C.mFam (X : K[X]) * DFam (X : K[X])) k f = C.μ k (C.χ k / (X : K[X])) f • C.toV k 1 := by
  have hμ := μ_div_mul_apply C hX 1 f
  rw [mul_one, one_mul] at hμ
  rw [← toPoly_inj, toPoly_one_sub_m_D_apply, map_smul,
    C.toPoly_toV_of_degree_lt (by rw [degree_one]; exact_mod_cast hk), hμ, pairS_apply, natDegree_X, leadingCoeff_X, inv_one, mul_one,
    ← modByMonic_eq_mod _ monic_X, modByMonic_X, coeff_C_zero, smul_eq_C_mul, mul_one]

theorem degree_χ_div_X_lt (k : ℕ) : (C.χ k / (X : K[X])).degree < k := by
  rw [← C.degree_χ k]
  exact degree_div_lt (C.χ_ne_zero k) (by rw [degree_X]; exact zero_lt_one)

theorem E_apply {k : ℕ} (hk : 0 < k) (f : V K k) :
    ((1 : B K) - DFam (X : K[X]) * C.mFam (X : K[X])) k f = C.μ k 1 f • C.toV k (C.χ k / (X : K[X])) := by
  set F := toPoly f
  set c := F.coeff (k - 1)
  have hF := degree_toPoly_lt f
  have hq : ((X : K[X]) * F - Polynomial.C c * C.χ k).degree < k := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_C_mul]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [coeff_X_mul]
    rcases eq_or_lt_of_le hm with h | h
    · have h1 : (C.χ k).coeff (m' + 1) = 1 := by
        have := (C.monic_χ k).coeff_natDegree
        rw [C.natDegree_χ k] at this
        rwa [← h]
      rw [h1, mul_one, show m' = k - 1 by omega]
      exact sub_self _
    · rw [coeff_eq_zero_of_degree_lt (hF.trans_le (by exact_mod_cast (by omega : k ≤ m'))),
        coeff_eq_zero_of_degree_lt ((C.degree_χ k).trans_lt (by exact_mod_cast h)), mul_zero,
        sub_zero]
  have hmod : ((X : K[X]) * F) %ₘ C.χ k = X * F - Polynomial.C c * C.χ k := by
    rw [modByMonic_eq_of_dvd_sub (C.monic_χ k) (p₂ := (X : K[X]) * F - Polynomial.C c * C.χ k)
      ⟨Polynomial.C c, by ring⟩, (modByMonic_eq_self_iff (C.monic_χ k)).2 (by rwa [C.degree_χ])]
  have hdiv : (X * F - Polynomial.C c * C.χ k) / X = F - c • (C.χ k / (X : K[X])) := by
    rw [sub_eq_add_neg, Polynomial.add_div, mul_div_cancel_left₀ _ X_ne_zero,
      show -(Polynomial.C c * C.χ k) = (-c) • C.χ k by rw [smul_eq_C_mul, C_neg, neg_mul],
      smul_div_poly, neg_smul, ← sub_eq_add_neg]
  have hμ : C.μ k 1 f = c := by
    rw [ChiData.μ_apply, one_mul, C.res_of_degree_lt hF]
  rw [← toPoly_inj, map_smul, C.toPoly_toV_of_degree_lt (degree_χ_div_X_lt C k), hμ]
  simp only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, LinearMap.sub_apply, one_apply_eq_self,
    mul_apply_eq_comp, map_sub, ChiData.mFam_apply, DFam_apply, toPoly_D, ChiData.toPoly_m]
  rw [hmod, hdiv]; ring

/-- The bottom rank-one `tᵖ ⊗ μ_{χ/S · h}` is `m_p P D_S m_{t h}`. -/
theorem rankOne_bot_eq {S : K[X]} {k : ℕ} (hSX : S * X ∣ C.χ k) (hk : 0 < k) (p h : K[X]) :
    rankOne (C.toV k p) (C.μ k (C.χ k / S * h)) =
      (C.mFam p * ((1 : B K) - C.mFam (X : K[X]) * DFam (X : K[X])) * DFam S * C.mFam (X * h)) k := by
  have hS0 : S ≠ 0 := by rintro rfl; exact C.χ_ne_zero k (by simpa using hSX)
  have hX : X ∣ C.χ k := (dvd_mul_left X S).trans hSX
  have key : C.μ k (C.χ k / (X : K[X])) ∘ₗ D k S ∘ₗ C.m k (X * h) = C.μ k (C.χ k / S * h) := by
    rw [← LinearMap.comp_assoc, C.μ_comp_D (degree_χ_div_X_lt C k),
      C.μ_comp_m, div_div_eq_div_mul, div_eq_div_mul_mul hSX hS0 X_ne_zero]
    congr 1; ring
  refine LinearMap.ext fun f => ?_
  simp only [Pi.mul_apply, mul_apply_eq_comp, ChiData.mFam_apply, DFam_apply, rankOne_apply]
  rw [P_apply C hX hk, map_smul, ChiData.m_toV, mul_one, ← key]
  rfl

/-- The top rank-one `χ/S · w ⊗ μ_{tʲ}` is `m_{t w} D_S E m_{tʲ}`. -/
theorem rankOne_top_eq {S : K[X]} {k : ℕ} (hSX : S * X ∣ C.χ k) (hk : 0 < k) (w : K[X])
    (j : ℕ) : rankOne (C.toV k (C.χ k / S * w)) (C.μ k ((X : K[X]) ^ j)) =
      (C.mFam (X * w) * DFam S * ((1 : B K) - DFam (X : K[X]) * C.mFam (X : K[X])) * C.mFam ((X : K[X]) ^ j)) k := by
  have hS0 : S ≠ 0 := by rintro rfl; exact C.χ_ne_zero k (by simpa using hSX)
  refine LinearMap.ext fun f => ?_
  simp only [Pi.mul_apply, mul_apply_eq_comp, ChiData.mFam_apply, DFam_apply, rankOne_apply]
  rw [E_apply C hk, map_smul, map_smul, C.D_toV_of_degree_lt _ (degree_χ_div_X_lt C k),
    ChiData.m_toV, div_div_eq_div_mul, div_eq_div_mul_mul hSX hS0 X_ne_zero,
    show C.μ k 1 (C.m k (X ^ j) f) = C.μ k ((X : K[X]) ^ j) f by
      rw [← LinearMap.comp_apply, C.μ_comp_m, mul_one]]
  congr 2; ring

theorem mem_Q_of_eventually_eq {a b : B K} (ha : a ∈ C.A) (h : ∀ᶠ k in atTop, b k = a k) :
    b ∈ C.Q :=
  ⟨a, ha, mem_finSupp.2 (h.mono fun k hk => by rw [Pi.sub_apply, hk, sub_self])⟩

theorem botπ_eq_sum (S : K[X]) (m k : ℕ) (f : V K k) :
    botπ C S m k f = ∑ j : Fin m, C.μ k (C.χ k / S * hornerS S j) f • Pi.single j 1 := by
  conv_lhs => rw [← Finset.univ_sum_single (botπ C S m k f)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [botπ_apply, ← Pi.single_smul', smul_eq_mul, mul_one]

theorem topπ_eq_sum (m k : ℕ) (f : V K k) :
    topπ C m k f = ∑ j : Fin m, C.μ k (X ^ (j : ℕ)) f • Pi.single j 1 := by
  conv_lhs => rw [← Finset.univ_sum_single (topπ C m k f)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [topπ_apply, ← Pi.single_smul', smul_eq_mul, mul_one]

theorem ρB_mem_Q {S : K[X]} (hS0 : S ≠ 0) (T : Module.End K (Fin S.natDegree → K)) :
    ρB C S T ∈ C.Q := by
  refine mem_Q_of_eventually_eq C (a := ∑ j : Fin S.natDegree,
    C.mFam (toPoly (T (Pi.single j 1))) * ((1 : B K) - C.mFam (X : K[X]) * DFam (X : K[X])) * DFam S *
      C.mFam (X * hornerS S j))
    (sum_mem fun j _ => mul_mem (mul_mem (mul_mem (C.mFam_mem_A _)
      (sub_mem (one_mem _) (mul_mem (C.mFam_mem_A _) (C.DFam_mem_A _)))) (C.DFam_mem_A _))
      (C.mFam_mem_A _)) ?_
  filter_upwards [eventually_dvd C (mul_ne_zero hS0 X_ne_zero), eventually_gt_atTop 0]
    with k hk hk0
  rw [Finset.sum_apply]
  simp only [← rankOne_bot_eq C hk hk0]
  refine LinearMap.ext fun f => ?_
  simp only [ρB, LinearMap.comp_apply, botπ_eq_sum, map_sum, map_smul, LinearMap.sum_apply,
    rankOne_apply, botι_apply]

theorem ρT_mem_Q {S : K[X]} (hS0 : S ≠ 0) (T : Module.End K (Fin S.natDegree → K)) :
    ρT C S T ∈ C.Q := by
  refine mem_Q_of_eventually_eq C (a := ∑ j : Fin S.natDegree,
    C.mFam (X * hornerLin S _ (T (Pi.single j 1))) * DFam S *
      ((1 : B K) - DFam (X : K[X]) * C.mFam (X : K[X])) * C.mFam ((X : K[X]) ^ (j : ℕ)))
    (sum_mem fun j _ => mul_mem (mul_mem (mul_mem (C.mFam_mem_A _) (C.DFam_mem_A _))
      (sub_mem (one_mem _) (mul_mem (C.DFam_mem_A _) (C.mFam_mem_A _)))) (C.mFam_mem_A _)) ?_
  filter_upwards [eventually_dvd C (mul_ne_zero hS0 X_ne_zero), eventually_gt_atTop 0]
    with k hk hk0
  rw [Finset.sum_apply]
  simp only [← rankOne_top_eq C hk hk0]
  refine LinearMap.ext fun f => ?_
  simp only [ρT, LinearMap.comp_apply, topπ_eq_sum, map_sum, map_smul, LinearMap.sum_apply,
    rankOne_apply, topι_apply]

end Systems

end RegQ

end BiToeplitz

end DartLean
