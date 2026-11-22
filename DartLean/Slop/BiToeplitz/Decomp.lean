module

public import DartLean.Slop.BiToeplitz.JIdeal
public import DartLean.Slop.Regular.EndVonNeumannRegular

@[expose] public section

/-! # The bi-Toeplitz model: small elements of `Q` are finite-rank bottom-plus-top operators

Part of the proof that the bi-Toeplitz ring `Q` is von Neumann regular.

* `RegQ.exists_decomp` — every small `y ∈ Q` is eventually `ρB S T₁ + ρT S T₂` for some `S ≠ 0`
  and `T₁, T₂ ∈ End_K (K^(deg S))`.  With `S₀ = tⁿ` (`n` the smallness parameter) and the
  coordinate projections `Π_b = botι ∘ botπ`, `Π_t = topι ∘ topπ` of `S₀`, one has
  `y = Π_b y + (1 - Π_b) y Π_t` eventually; the top germ of `y` (with multiplier `G`) rewrites
  the functionals of `Π_b y` and the vectors of `y Π_t` in the dual systems of `S = S₀ G`.
* `RegQ.exists_inner_of_small` — every small `y ∈ Q` has `x ∈ Q` with `y x y - y` finitely
  supported.
-/

open Polynomial Filter

namespace DartLean

namespace BiToeplitz

namespace RegQ

variable {K : Type*} [Field K] (C : ChiData K)

theorem botπ_X_pow {n k : ℕ} (hX : (X : K[X]) ^ n ∣ C.χ k) (h : V K k) :
    botπ C (X ^ n) ((X : K[X]) ^ n).natDegree k h = ofPoly _ (toPoly h) := by
  funext i
  have hi : (i : ℕ) < n := by simpa using i.isLt
  rw [botπ_apply, μ_div_mul_apply C hX, pairS_X_pow_horner_mul hi, ofPoly_apply]

theorem botι_botπ_X_pow {n k : ℕ} (hX : (X : K[X]) ^ n ∣ C.χ k) (h : V K k)
    (hd : (toPoly h).degree < n) :
    botι C _ k (botπ C (X ^ n) ((X : K[X]) ^ n).natDegree k h) = h := by
  rw [botπ_X_pow C hX, botι_apply, toPoly_ofPoly (by rwa [natDegree_X_pow]), C.toV_toPoly]

theorem natDegree_add_lt_of_topπ {m k : ℕ} (hk : m < k) {g : V K k} (h0 : topπ C m k g = 0) :
    (toPoly g).natDegree + m < k := by
  by_contra hcon
  have hg0 : toPoly g ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hcon; omega
  have hD : (toPoly g).natDegree < k := (natDegree_lt_iff_degree_lt hg0).2 (degree_toPoly_lt g)
  set D := (toPoly g).natDegree
  have hl : k - 1 - D < m := by omega
  have := congrFun h0 ⟨k - 1 - D, hl⟩
  rw [topπ_apply, Pi.zero_apply, ChiData.μ_apply] at this
  have hX := pow_ne_zero (k - 1 - D) (X_ne_zero (R := K))
  have hdeg : ((X : K[X]) ^ (k - 1 - D) * toPoly g).degree < k := by
    rw [degree_eq_natDegree (mul_ne_zero hX hg0), natDegree_mul hX hg0, natDegree_X_pow]
    exact_mod_cast (by omega)
  rw [C.res_of_degree_lt hdeg, coeff_X_pow_mul', ite_eq_left (by omega),
    show k - 1 - (k - 1 - D) = D by omega, coeff_natDegree] at this
  exact leadingCoeff_ne_zero.2 hg0 this

theorem hornerLin_single (S : K[X]) {m : ℕ} (j : Fin m) :
    hornerLin S m (Pi.single j 1) = hornerS S j := by
  rw [hornerLin_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem topι_coef {S : K[X]} {k : ℕ} (hS : S ∣ C.χ k) (u : K[X]) :
    topι C S S.natDegree k (fun i => pairS S (X ^ (i : ℕ) * u)) = C.toV k (C.χ k / S * u) := by
  have hS0 : S ≠ 0 := by rintro rfl; exact C.χ_ne_zero k (by simpa using hS)
  rw [topι_apply, hornerLin_apply]
  refine C.toV_eq_of_dvd_sub ?_
  obtain ⟨q, hq⟩ := dvd_sub_sum_hornerS hS0 u
  refine ⟨-q, ?_⟩
  conv_rhs => rw [← div_mul_eq_of_dvd hS hS0]
  rw [show C.χ k / S * ∑ j : Fin S.natDegree, pairS S (X ^ (j : ℕ) * u) • hornerS S j -
    C.χ k / S * u = -(C.χ k / S * (u - ∑ j : Fin S.natDegree,
      pairS S (X ^ (j : ℕ) * u) • hornerS S j)) by ring, hq]
  ring

/-- **Decomposition of small elements of `Q`.** -/
theorem exists_decomp {y : B K} (hy : y ∈ C.Q) (hs : IsSmall y) :
    ∃ S : K[X], S ≠ 0 ∧ ∃ T₁ T₂ : Module.End K (Fin S.natDegree → K),
      ∀ᶠ k in atTop, y k = ρB C S T₁ k + ρT C S T₂ k := by
  obtain ⟨n, hn⟩ := hs
  obtain ⟨G, hG, hgerm⟩ := topGerm_of_mem_Q C hy
  set S₀ : K[X] := X ^ n with hS₀def
  have hS₀ : S₀ ≠ 0 := pow_ne_zero _ X_ne_zero
  set N₀ := S₀.natDegree with hN₀def
  have hN₀ : N₀ = n := natDegree_X_pow n
  choose u v hu hv using fun i : Fin N₀ => hgerm S₀ (hornerS S₀ i) hS₀
  set S := S₀ * G with hSdef
  have hS : S ≠ 0 := mul_ne_zero hS₀ hG
  set N := S.natDegree with hNdef
  have hnN : N₀ ≤ N := by rw [hNdef, natDegree_mul hS₀ hG]; omega
  let M₁ : (Fin N → K) →ₗ[K] (Fin N₀ → K) :=
    LinearMap.pi fun i => ∑ j : Fin N, pairS S (X ^ (j : ℕ) * v i) • LinearMap.proj j
  let Emb : (Fin N₀ → K) →ₗ[K] (Fin N → K) := ofPoly N ∘ₗ toPoly
  let M₂ : (Fin N₀ → K) →ₗ[K] (Fin N → K) :=
    ∑ j : Fin N₀, (LinearMap.proj j).smulRight (fun i : Fin N => pairS S (X ^ (i : ℕ) * u j))
  let R : (Fin N → K) →ₗ[K] (Fin N₀ → K) :=
    LinearMap.pi fun j : Fin N₀ => LinearMap.proj (Fin.castLE hnN j)
  refine ⟨S, hS, Emb ∘ₗ M₁, M₂ ∘ₗ R, ?_⟩
  filter_upwards [hn, eventually_all.2 hu, eventually_all.2 hv,
    eventually_dvd C (mul_ne_zero hS₀ hS), eventually_gt_atTop n] with k hk hku hkv hkd hkn
  have hS₀k : S₀ ∣ C.χ k := (dvd_mul_right _ _).trans hkd
  have hSk : S ∣ C.χ k := (dvd_mul_left _ _).trans hkd
  -- the bottom identity
  have hB : ∀ f', botπ C S₀ N₀ k (y k f') = M₁ (botπ C S N k f') := by
    intro f'; funext i
    rw [botπ_apply, ← LinearMap.comp_apply, hkv i, μ_div_mul_apply C hSk]
    obtain ⟨q, hq⟩ := dvd_sub_sum_hornerS hS (v i)
    rw [pairS_eq_of_dvd_sub (q := (∑ j : Fin N, pairS S (X ^ (j : ℕ) * v i) • hornerS S j) *
      toPoly f') ⟨q * toPoly f', by rw [← sub_mul, hq]; ring⟩]
    simp only [M₁, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, botπ_apply, μ_div_mul_apply C hSk,
      Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  -- the top identity
  have hT : ∀ c, y k (topι C S₀ N₀ k c) = topι C S N k (M₂ c) := by
    have : y k ∘ₗ topι C S₀ N₀ k = topι C S N k ∘ₗ M₂ := by
      refine LinearMap.pi_ext fun j x => ?_
      rw [show (Pi.single j x : Fin N₀ → K) = x • Pi.single j 1 by
        rw [← Pi.single_smul', smul_eq_mul, mul_one]]
      simp only [LinearMap.comp_apply, map_smul]
      congr 1
      rw [topι_apply, hornerLin_single, hku j]
      have hM : M₂ (Pi.single j 1) = fun i : Fin N => pairS S (X ^ (i : ℕ) * u j) := by
        simp only [M₂, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
        rw [Finset.sum_eq_single j]
        · rw [Pi.single_eq_same, one_smul]
        · intro b _ hb; rw [Pi.single_eq_of_ne hb, zero_smul]
        · simp
      rw [hM, topι_coef C hSk]
    exact fun c => LinearMap.congr_fun this c
  have hZ : ∀ w, botπ C S₀ N₀ k (topι C S N k w) = 0 := fun w => botπ_toV_div C hkd _
  have hEmb : ∀ x, botι C N k (Emb x) = botι C N₀ k x := fun x => by
    simp only [Emb, LinearMap.comp_apply, botι_apply]
    rw [toPoly_ofPoly ((degree_toPoly_lt x).trans_le (by exact_mod_cast hnN))]
  have hR : ∀ f', R (topπ C N k f') = topπ C N₀ k f' := fun f' => rfl
  refine LinearMap.ext fun f => ?_
  set a := topπ C N₀ k f
  set g := f - topι C S₀ N₀ k a with hg
  have hga : topπ C N₀ k g = 0 := by
    rw [hg, map_sub, topπ_topι C hS₀k, sub_self]
  have hgd : (toPoly g).natDegree + n < k := by
    have := natDegree_add_lt_of_topπ C (by omega) hga; omega
  have hyg : (toPoly (y k g)).degree < n := hk g hgd
  have hPi : botι C N₀ k (botπ C S₀ N₀ k (y k g)) = y k g := botι_botπ_X_pow C hS₀k _ hyg
  have hf : f = g + topι C S₀ N₀ k a := by rw [hg, sub_add_cancel]
  have hyf : y k f = y k g + topι C S N k (M₂ a) := by
    conv_lhs => rw [hf]
    rw [map_add, hT]
  simp only [LinearMap.add_apply, ρB, ρT, LinearMap.comp_apply]
  change y k f = botι C N k (Emb (M₁ (botπ C S N k f))) + topι C S N k (M₂ (R (topπ C N k f)))
  rw [hEmb, hR, ← hB, hyf, map_add, hZ, add_zero, hPi]

/-- **Every small element of `Q` is regular modulo `⊕ End(V_k)`, with an inner inverse in `Q`.** -/
theorem exists_inner_of_small {y : B K} (hy : y ∈ C.Q) (hs : IsSmall y) :
    ∃ x ∈ C.Q, y * x * y - y ∈ finSupp K := by
  obtain ⟨S, hS, T₁, T₂, hyT⟩ := exists_decomp C hy hs
  obtain ⟨X₁, hX₁⟩ := EndVNR.isVonNeumannRegular_moduleEnd (K := K) (V := Fin S.natDegree → K) T₁
  obtain ⟨X₂, hX₂⟩ := EndVNR.isVonNeumannRegular_moduleEnd (K := K) (V := Fin S.natDegree → K) T₂
  refine ⟨ρB C S X₁ + ρT C S X₂, add_mem (ρB_mem_Q C hS X₁) (ρT_mem_Q C hS X₂), ?_⟩
  filter_upwards [hyT, eventually_ρ_inner C hS hX₁.symm hX₂.symm] with k hk hk'
  have hk2 : y k = (ρB C S T₁ + ρT C S T₂) k := hk
  rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, hk2, ← Pi.mul_apply, ← Pi.mul_apply, hk',
    sub_self]

end RegQ

end BiToeplitz

end DartLean
