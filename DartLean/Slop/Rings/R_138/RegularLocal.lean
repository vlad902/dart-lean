module

public import DartLean.Slop.Rings.R_138.NishimuraLemma11
public import MathlibPRs.PR29802.RingTheory.RegularLocalRing.Localization
public import DartLean.Slop.Rings.R_138.Noetherian

@[expose] public section

namespace DartLean

open MvPolynomial IsLocalRing

/-! # `R = S_N = K[z₁,z₂,z₃]_{(z)}` is a three-dimensional regular local ring

`Rsub_138` is Noetherian (`Rsub_138_isNoetherianRing`) and local, with maximal ideal
`(z₁,z₂,z₃)R` — so `spanFinrank 𝔪 ≤ 3` — and the chain of primes
`(0) ⊊ (z₁)R ⊊ (z₁,z₂)R ⊊ 𝔪` gives `dim R ≥ 3`.  Hence `R` is regular local
(`IsRegularLocalRing.of_spanFinrank_maximalIdeal_le`), and therefore `R[X]` is a regular ring
(Auslander–Buchsbaum–Serre, `MathlibPRs/PR29802`, plus
`Polynomial.isRegularRing_of_isRegularRing`). -/

instance Rsub_138_isLocalRing : IsLocalRing Rsub_138 :=
  IsLocalization.AtPrime.isLocalRing Rsub_138 N_138

/-- `𝔪_R = N·R`. -/
theorem Rsub_138_maximalIdeal_eq_map :
    N_138.map (algebraMap S_138 Rsub_138) = maximalIdeal Rsub_138 :=
  IsLocalization.AtPrime.map_eq_maximalIdeal N_138 Rsub_138

theorem primeCompl_disjoint_138 {I : Ideal S_138} (hIN : I ≤ N_138) :
    Disjoint (N_138.primeCompl : Set S_138) (I : Set S_138) := by
  rw [Set.disjoint_left]
  intro x hx hxI
  exact hx (hIN hxI)

theorem map_isPrime_138 {I : Ideal S_138} (hI : I.IsPrime) (hIN : I ≤ N_138) :
    (I.map (algebraMap S_138 Rsub_138)).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint N_138.primeCompl Rsub_138 I hI
    (primeCompl_disjoint_138 hIN)


theorem notMem_map_138 {I : Ideal S_138} (hI : I.IsPrime) (hIN : I ≤ N_138) {x : S_138}
    (hx : x ∉ I) : algebraMap S_138 Rsub_138 x ∉ I.map (algebraMap S_138 Rsub_138) := by
  intro hcon
  refine hx ?_
  have hu := IsLocalization.under_map_of_isPrime_disjoint N_138.primeCompl Rsub_138 hI
    (primeCompl_disjoint_138 hIN)
  rw [← hu]
  exact hcon

theorem mem_map_138 {I : Ideal S_138} {x : S_138} (hx : x ∈ I) :
    algebraMap S_138 Rsub_138 x ∈ I.map (algebraMap S_138 Rsub_138) :=
  Ideal.mem_map_of_mem _ hx

/-! ### The chain `(0) ⊊ (z₁) ⊊ (z₁,z₂) ⊊ 𝔪` -/

theorem span_za_zero_isPrime_138 : (Ideal.span ({za_138 0} : Set S_138)).IsPrime := by
  rw [Ideal.span_singleton_prime (by rw [za_138]; exact X_ne_zero _)]
  rw [za_138]; exact prime_X

theorem span_za_zero_le_N_138 : Ideal.span ({za_138 0} : Set S_138) ≤ N_138 := by
  rw [Ideal.span_le]; rintro _ rfl; exact za_138_mem_N 0

theorem span_za_le_N_138 : Ideal.span ({za_138 0, za_138 1} : Set S_138) ≤ N_138 := by
  rw [Ideal.span_le]; rintro _ (rfl | rfl) <;> [exact za_138_mem_N 0; exact za_138_mem_N 1]

theorem za_two_notMem_span_za_138 :
    za_138 2 ∉ Ideal.span ({za_138 0, za_138 1} : Set S_138) := by
  rw [span_za_eq_ker_ev_138]
  intro hcon
  have hz : ev_138 (za_138 2) = 0 := hcon
  rw [ev_138_za] at hz
  simp only [ite_true] at hz
  exact Polynomial.X_ne_zero hz

/-- `dim R ≥ 3`, via the chain `(0) ⊊ (z₁)R ⊊ (z₁,z₂)R ⊊ 𝔪_R`. -/
theorem three_le_ringKrullDim_Rsub_138 : 3 ≤ ringKrullDim Rsub_138 := by
  classical
  set f := algebraMap S_138 Rsub_138 with hf
  set P₁ := (Ideal.span ({za_138 0} : Set S_138)).map f with hP₁
  set P₂ := (Ideal.span ({za_138 0, za_138 1} : Set S_138)).map f with hP₂
  have hP₁p : P₁.IsPrime := map_isPrime_138 span_za_zero_isPrime_138 span_za_zero_le_N_138
  have hP₂p : P₂.IsPrime := map_isPrime_138 span_za_138_isPrime span_za_le_N_138
  have hmp : N_138.map f = maximalIdeal Rsub_138 := Rsub_138_maximalIdeal_eq_map
  have hbot : (⊥ : Ideal Rsub_138).IsPrime := by infer_instance
  have h01 : (⊥ : Ideal Rsub_138) < P₁ := by
    refine lt_of_le_of_ne bot_le fun h => ?_
    have hmem : f (za_138 0) ∈ P₁ := mem_map_138 (Ideal.mem_span_singleton_self _)
    rw [← h] at hmem
    have hz : f (za_138 0) = 0 := by simpa using hmem
    have h0 : za_138 0 = 0 :=
      IsLocalization.injective Rsub_138 N_138.primeCompl_le_nonZeroDivisors
        (by rw [hz, map_zero])
    rw [za_138] at h0
    exact X_ne_zero _ h0
  have h12 : P₁ < P₂ := by
    refine lt_of_le_of_ne (Ideal.map_mono (Ideal.span_le.2 (by rintro _ rfl; exact Ideal.subset_span (by simp)))) fun h => ?_
    refine notMem_map_138 span_za_zero_isPrime_138 span_za_zero_le_N_138
      za_one_notMem_span_za_zero_138 ?_
    rw [← hP₁, h]
    exact mem_map_138 (Ideal.subset_span (by simp))
  have h23 : P₂ < maximalIdeal Rsub_138 := by
    rw [← hmp]
    refine lt_of_le_of_ne (Ideal.map_mono span_za_le_N_138) fun h => ?_
    refine notMem_map_138 span_za_138_isPrime span_za_le_N_138 za_two_notMem_span_za_138 ?_
    rw [← hP₂, h]
    exact mem_map_138 (za_138_mem_N 2)
  have hser : (3 : ℕ) ≤ Order.krullDim (PrimeSpectrum Rsub_138) := by
    have h := Order.LTSeries.length_le_krullDim (α := PrimeSpectrum Rsub_138)
      { length := 3
        toFun := ![⟨⊥, hbot⟩, ⟨P₁, hP₁p⟩, ⟨P₂, hP₂p⟩,
          ⟨maximalIdeal Rsub_138, (maximalIdeal.isMaximal _).isPrime⟩]
        step := fun i => by
          fin_cases i
          · exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).1 h01
          · exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).1 h12
          · exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).1 h23 }
    simpa using h
  have hEq : ringKrullDim Rsub_138 = Order.krullDim (PrimeSpectrum Rsub_138) := rfl
  rw [hEq]
  exact_mod_cast hser

theorem Rsub_138_maximalIdeal_eq_span :
    maximalIdeal Rsub_138 = Ideal.span (Set.range fun i => algebraMap S_138 Rsub_138 (za_138 i)) := by
  rw [← Rsub_138_maximalIdeal_eq_map, N_138_eq_span, Ideal.map_span, ← Set.range_comp]
  rfl

theorem Rsub_138_spanFinrank_le_three :
    (maximalIdeal Rsub_138).spanFinrank ≤ 3 := by
  classical
  have hs : ((Finset.univ.image (fun i => algebraMap S_138 Rsub_138 (za_138 i)) :
      Finset Rsub_138) : Set Rsub_138)
      = Set.range (fun i => algebraMap S_138 Rsub_138 (za_138 i)) := by simp
  rw [Rsub_138_maximalIdeal_eq_span, ← hs]
  refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)) ?_
  rw [Set.ncard_coe_finset]
  simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
    (f := fun i => algebraMap S_138 Rsub_138 (za_138 i)))

/-- **`R = S_N` is a three-dimensional regular local ring.** -/
instance Rsub_138_isRegularLocalRing : IsRegularLocalRing Rsub_138 := by
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  refine le_trans ?_ three_le_ringKrullDim_Rsub_138
  exact_mod_cast Rsub_138_spanFinrank_le_three

instance Rsub_138_isRegularRing : IsRegularRing Rsub_138 :=
  isRegularRing_of_isRegularLocalRing _

theorem Rsub_138_ringKrullDim_eq : ringKrullDim Rsub_138 = 3 := by
  refine le_antisymm ?_ three_le_ringKrullDim_Rsub_138
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := Rsub_138)]
  exact_mod_cast Rsub_138_spanFinrank_le_three

/-! ### `(q_k, z_{1k}, z_{2k})R` is `𝔪`-primary -/

/-- **The singular locus of `R[α_k]` meets only the closed fibre.**  If a prime `𝔮` of
`R = S_N` contains `q_k, z_{1k}, z_{2k}` then `𝔮 = 𝔪_R`.

Otherwise `(0) ⊊ (π)R ⊊ (z_{1k},z_{2k})R ⊊ 𝔮 ⊊ 𝔪_R` would be a chain of length four in a
three-dimensional ring: `(z_{1k},z_{2k})S` is prime and avoids `q_k` (Nishimura's Lemma 1.1,
`nishimura_11_138`), and `π` is a prime factor of `z_{1k}` inside it, which cannot also divide
`z_{2k}` (`zz_no_common_prime_138`). -/
theorem eq_maximalIdeal_of_mem_138 {k : ℕ} {𝔮 : Ideal Rsub_138} (h𝔮 : 𝔮.IsPrime)
    (hq : algebraMap S_138 Rsub_138 (q_138 k) ∈ 𝔮)
    (hw0 : algebraMap S_138 Rsub_138 (zz_138 0 k) ∈ 𝔮)
    (hw1 : algebraMap S_138 Rsub_138 (zz_138 1 k) ∈ 𝔮) :
    𝔮 = maximalIdeal Rsub_138 := by
  classical
  by_contra hne
  obtain ⟨hPprime, hPq⟩ := nishimura_11_138 k
  set f := algebraMap S_138 Rsub_138 with hf
  set W : Ideal S_138 := Ideal.span ({zz_138 0 k, zz_138 1 k} : Set S_138) with hW
  have hWN : W ≤ N_138 := by
    rw [hW, Ideal.span_le]
    rintro _ (rfl | rfl) <;> [exact zz_138_mem_N 0 k; exact zz_138_mem_N 1 k]
  set 𝔭 := W.map f with h𝔭
  have h𝔭p : 𝔭.IsPrime := map_isPrime_138 hPprime hWN
  -- a prime factor `π` of `z_{1k}` inside `W`
  have hne0 : zz_138 0 k ≠ 0 := zz_138_ne_zero (Or.inl rfl) k
  obtain ⟨t, ht⟩ := (UniqueFactorizationMonoid.factors_prod hne0).symm.dvd
  have hmem : (UniqueFactorizationMonoid.factors (zz_138 0 k)).prod ∈ W := by
    rw [ht]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  obtain ⟨π, hπmem, hπW⟩ := hPprime.multiset_prod_mem_iff_exists_mem _ |>.1 hmem
  have hπ : Prime π := UniqueFactorizationMonoid.prime_of_factor π hπmem
  have hπdvd : π ∣ zz_138 0 k := UniqueFactorizationMonoid.dvd_of_mem_factors hπmem
  set Pi : Ideal S_138 := Ideal.span ({π} : Set S_138) with hPi
  have hPiP : Pi.IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  have hPiW : Pi ≤ W := by rw [hPi, Ideal.span_le]; rintro _ rfl; exact hπW
  have hPiN : Pi ≤ N_138 := le_trans hPiW hWN
  set 𝔮₀ := Pi.map f with h𝔮₀
  have h𝔮₀p : 𝔮₀.IsPrime := map_isPrime_138 hPiP hPiN
  -- the four strict inclusions
  have hbot : (⊥ : Ideal Rsub_138) < 𝔮₀ := by
    refine lt_of_le_of_ne bot_le fun h => ?_
    have hm : f π ∈ 𝔮₀ := mem_map_138 (Ideal.mem_span_singleton_self _)
    rw [← h] at hm
    have hm0 : f π = 0 := by simpa using hm
    exact hπ.ne_zero (IsLocalization.injective Rsub_138 N_138.primeCompl_le_nonZeroDivisors
      (by rw [hm0, map_zero]))
  have h1 : 𝔮₀ < 𝔭 := by
    refine lt_of_le_of_ne (Ideal.map_mono hPiW) fun h => ?_
    have hw1mem : f (zz_138 1 k) ∈ 𝔮₀ := by
      rw [h]; exact mem_map_138 (Ideal.subset_span (by simp))
    have : zz_138 1 k ∈ Pi := by
      by_contra hcon
      exact notMem_map_138 hPiP hPiN hcon hw1mem
    exact zz_no_common_prime_138 k hπ hπdvd (Ideal.mem_span_singleton.1 this)
  have h2 : 𝔭 < 𝔮 := by
    refine lt_of_le_of_ne ?_ fun h => ?_
    · rw [h𝔭, Ideal.map_le_iff_le_comap, hW, Ideal.span_le]
      rintro _ (rfl | rfl) <;> [exact hw0; exact hw1]
    · refine notMem_map_138 hPprime hWN (hPq k le_rfl) ?_
      rw [← h𝔭, h]; exact hq
  have h3 : 𝔮 < maximalIdeal Rsub_138 :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal h𝔮.ne_top) hne
  have hser : (4 : ℕ) ≤ Order.krullDim (PrimeSpectrum Rsub_138) := by
    have h := Order.LTSeries.length_le_krullDim (α := PrimeSpectrum Rsub_138)
      { length := 4
        toFun := ![⟨⊥, inferInstance⟩, ⟨𝔮₀, h𝔮₀p⟩, ⟨𝔭, h𝔭p⟩, ⟨𝔮, h𝔮⟩,
          ⟨maximalIdeal Rsub_138, (maximalIdeal.isMaximal _).isPrime⟩]
        step := fun i => by
          fin_cases i
          · exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).1 hbot
          · exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).1 h1
          · exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).1 h2
          · exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).1 h3 }
    simpa using h
  have hEq : ringKrullDim Rsub_138 = Order.krullDim (PrimeSpectrum Rsub_138) := rfl
  rw [Rsub_138_ringKrullDim_eq] at hEq
  rw [← hEq] at hser
  norm_num at hser

end DartLean
