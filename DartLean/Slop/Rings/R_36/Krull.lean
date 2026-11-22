module

public import DartLean.Slop.Rings.R_36.IntCoeff
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.Data.Nat.Prime.Int

@[expose] public section

open Polynomial

namespace DartLean

/-! # The Krull dimension of `RING_000036 = ℤ + xℚ[x]` is `2`

The `D + M` construction with `D = ℤ`, `K = ℚ`, `M = xℚ[x]` inside `T = ℚ[x] = K + M`.
Rather than classifying every prime (the route via Gilmer's
`dim (D + M)` formula), the whole computation follows from two cheap structural facts:

* **A prime containing a nonzero integer is maximal.**  If `n ≠ 0` lies in `P` then
  `M ≤ P`, because every `m ∈ M = xℚ[x]` factors as `n · (n⁻¹ m)` with `n⁻¹ m ∈ M ⊆ R`.
  So `P` contains `ker (R ↠ ℤ)` and corresponds to a nonzero prime of `ℤ`, which is maximal.
* **`ℚ[x]` is the localization of `R` at the nonzero integers.**  Every `t ∈ ℚ[x]` is
  `d⁻¹ · (d · t)` with `d` the denominator of `t(0)`, and `d · t ∈ R`.  So the primes of `R`
  containing no nonzero integer embed, order-preservingly, into `Spec ℚ[x]`, which has
  dimension `1`.

Together: in a chain `p₀ < p₁ < p₂ < p₃` the prime `p₂` is not maximal, hence contains no
nonzero integer, hence neither do `p₀`, `p₁`; so `p₀ < p₁ < p₂` becomes a chain of three primes
of `ℚ[x]` — impossible.  Conversely `0 ⊊ xℚ[x] ⊊ 2ℤ + xℚ[x]` realizes the value `2`.
-/

namespace R_36

/-- `M = xℚ[x]`, the kernel of the constant-coefficient surjection `ℤ + xℚ[x] ↠ ℤ`. -/
noncomputable def Mid : Ideal R_36 := RingHom.ker R_36intCoeff

theorem mem_Mid {f : R_36} : f ∈ Mid ↔ (f : Polynomial ℚ).coeff 0 = 0 := by
  rw [Mid, RingHom.mem_ker, R_36intCoeff_apply, Rat.num_eq_zero]

/-- The coercion of an integer of `ℤ + xℚ[x]` into `ℚ[x]` is the constant polynomial. -/
theorem coe_intCast (n : ℤ) : (((n : R_36) : Polynomial ℚ)) = C (n : ℚ) := by
  push_cast
  simp

/-- **An ideal of `ℤ + xℚ[x]` containing a nonzero integer contains all of `M = xℚ[x]`**:
`m = n · (n⁻¹ m)` and `n⁻¹ m` still has constant term `0`. -/
theorem Mid_le_of_intCast_mem {P : Ideal R_36} {n : ℤ} (hn : n ≠ 0) (hmem : (n : R_36) ∈ P) :
    Mid ≤ P := by
  intro f hf
  have hf0 : (f : Polynomial ℚ).coeff 0 = 0 := mem_Mid.mp hf
  have hn' : ((n : ℚ)) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hmemR : (C ((n : ℚ))⁻¹ * (f : Polynomial ℚ)) ∈ R_36 := ⟨0, by simp [hf0]⟩
  have hfac : f = (n : R_36) * ⟨C ((n : ℚ))⁻¹ * (f : Polynomial ℚ), hmemR⟩ := by
    apply Subtype.ext
    change (f : Polynomial ℚ) = ((n : R_36) : Polynomial ℚ) * (C ((n : ℚ))⁻¹ * (f : Polynomial ℚ))
    rw [coe_intCast, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hn', C_1, one_mul]
  rw [hfac]
  exact Ideal.mul_mem_right _ _ hmem

/-- **A prime of `ℤ + xℚ[x]` containing a nonzero integer is maximal.**  It contains
`ker (R ↠ ℤ)`, so it is the contraction of a nonzero prime of `ℤ`. -/
theorem isMaximal_of_intCast_mem {P : Ideal R_36} (hP : P.IsPrime) {n : ℤ} (hn : n ≠ 0)
    (hmem : (n : R_36) ∈ P) : P.IsMaximal := by
  have := hP
  have hker : RingHom.ker R_36intCoeff ≤ P := Mid_le_of_intCast_mem hn hmem
  have hmapP : (P.map R_36intCoeff).IsPrime :=
    Ideal.map_isPrime_of_surjective R_36intCoeff_surjective hker
  have hnmem : (n : ℤ) ∈ P.map R_36intCoeff := by
    have h := Ideal.mem_map_of_mem R_36intCoeff hmem
    simpa using h
  have hbot : P.map R_36intCoeff ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hnmem
    exact hn hnmem
  have hmax : (P.map R_36intCoeff).IsMaximal := IsPrime.to_maximal_ideal hbot
  have h2 := Ideal.comap_isMaximal_of_surjective R_36intCoeff R_36intCoeff_surjective
    (K := P.map R_36intCoeff)
  rw [Ideal.comap_map_of_surjective _ R_36intCoeff_surjective] at h2
  have hker' : Ideal.comap R_36intCoeff ⊥ ≤ P := hker
  rwa [sup_eq_left.mpr hker'] at h2

/-! ## `ℚ[x]` is the localization of `ℤ + xℚ[x]` at the nonzero integers -/

/-- The nonzero integers, as a submonoid of `ℤ + xℚ[x]`. -/
def S36 : Submonoid R_36 where
  carrier := {r | ∃ n : ℤ, n ≠ 0 ∧ r = (n : R_36)}
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro a b ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
    exact ⟨m * n, mul_ne_zero hm hn, by push_cast; ring⟩

theorem mem_S36 {r : R_36} : r ∈ S36 ↔ ∃ n : ℤ, n ≠ 0 ∧ r = (n : R_36) := Iff.rfl

theorem algebraMap_eq (r : R_36) : algebraMap R_36 (Polynomial ℚ) r = (r : Polynomial ℚ) := rfl

instance : IsLocalization S36 (Polynomial ℚ) := by
  refine (isLocalization_iff (M := S36) (S := Polynomial ℚ)).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨r, n, hn, rfl⟩
    rw [algebraMap_eq, coe_intCast]
    exact (Polynomial.isUnit_C (R := ℚ)).mpr (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn))
  · intro t
    have hden : (((t.coeff 0).den : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (t.coeff 0).den_ne_zero
    have hq : ∀ q : ℚ, ((q.den : ℚ)) * q = ((q.num : ℤ) : ℚ) := by
      intro q
      have hd : ((q.den : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have h := Rat.num_div_den q
      rw [div_eq_iff hd] at h
      rw [mul_comm]
      exact h.symm
    have hmem : (C ((((t.coeff 0).den : ℤ) : ℚ)) * t) ∈ R_36 := by
      refine ⟨(t.coeff 0).num, ?_⟩
      rw [Polynomial.coeff_C_mul]
      push_cast
      exact_mod_cast hq (t.coeff 0)
    refine ⟨⟨⟨C ((((t.coeff 0).den : ℤ) : ℚ)) * t, hmem⟩,
      ⟨(((t.coeff 0).den : ℤ) : R_36), ⟨((t.coeff 0).den : ℤ), by exact_mod_cast
        (t.coeff 0).den_ne_zero, rfl⟩⟩⟩, ?_⟩
    change t * ((((t.coeff 0).den : ℤ) : R_36) : Polynomial ℚ) = C _ * t
    rw [coe_intCast]
    ring
  · intro x y h
    refine ⟨1, ?_⟩
    have : (x : Polynomial ℚ) = (y : Polynomial ℚ) := h
    rw [Subtype.ext this]

/-- Primes of `ℤ + xℚ[x]` containing no nonzero integer are disjoint from the nonzero
integers. -/
theorem disjoint_S36 {I : Ideal R_36} (h : ∀ n : ℤ, n ≠ 0 → (n : R_36) ∉ I) :
    Disjoint (S36 : Set R_36) (I : Set R_36) := by
  rw [Set.disjoint_left]
  rintro r ⟨n, hn, rfl⟩ hmem
  exact h n hn hmem

/-- Extension to `ℚ[x]` is strictly monotone on the primes containing no nonzero integer. -/
theorem map_lt_map {I J : Ideal R_36} (hI : I.IsPrime) (hJ : J.IsPrime)
    (hdI : Disjoint (S36 : Set R_36) (I : Set R_36))
    (hdJ : Disjoint (S36 : Set R_36) (J : Set R_36)) (h : I < J) :
    I.map (algebraMap R_36 (Polynomial ℚ)) < J.map (algebraMap R_36 (Polynomial ℚ)) := by
  refine lt_of_le_of_ne (Ideal.map_mono h.le) ?_
  intro heq
  have hI' := IsLocalization.under_map_of_isPrime_disjoint S36 (Polynomial ℚ) hI hdI
  have hJ' := IsLocalization.under_map_of_isPrime_disjoint S36 (Polynomial ℚ) hJ hdJ
  rw [heq, hJ'] at hI'
  exact h.ne hI'.symm

/-! ## The two halves -/

theorem ringKrullDim_polynomial_rat : ringKrullDim (Polynomial ℚ) = 1 :=
  IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField ℚ)

/-- `ringKrullDim (ℤ + xℚ[x]) ≤ 2`. -/
theorem R_36_ringKrullDim_le_two : ringKrullDim R_36 ≤ 2 := by
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun p => ?_
  by_contra hcon
  push Not at hcon
  have h3 : 3 ≤ p.length := by
    by_contra hlt
    push Not at hlt
    have hle : (p.length : WithBot ℕ∞) ≤ (2 : WithBot ℕ∞) := by
      have h2' : p.length ≤ 2 := by omega
      exact_mod_cast h2'
    exact absurd hle (not_le.mpr hcon)
  set a := p ⟨0, by omega⟩ with ha
  set b := p ⟨1, by omega⟩ with hb
  set c := p ⟨2, by omega⟩ with hc
  set d := p ⟨3, by omega⟩ with hd
  have hab : a < b := p.strictMono (by simp [Fin.lt_def])
  have hbc : b < c := p.strictMono (by simp [Fin.lt_def])
  have hcd : c < d := p.strictMono (by simp [Fin.lt_def])
  -- `c` is not maximal, since `c < d` and `d ≠ ⊤`
  have hcnotmax : ¬ c.asIdeal.IsMaximal := by
    intro hmax
    have hlt : c.asIdeal < d.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hcd
    exact hlt.ne (hmax.eq_of_le d.isPrime.ne_top hlt.le)
  -- hence `c` contains no nonzero integer
  have hcint : ∀ n : ℤ, n ≠ 0 → (n : R_36) ∉ c.asIdeal := by
    intro n hn hmem
    exact hcnotmax (isMaximal_of_intCast_mem c.isPrime hn hmem)
  have hcle : b.asIdeal ≤ c.asIdeal := ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hbc).le
  have hble : a.asIdeal ≤ b.asIdeal := ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hab).le
  have hdc := disjoint_S36 hcint
  have hdb := disjoint_S36 (fun n hn hmem => hcint n hn (hcle hmem))
  have hda := disjoint_S36 (fun n hn hmem => hcint n hn (hcle (hble hmem)))
  -- transport the chain `a < b < c` to `ℚ[x]`
  set A := a.asIdeal.map (algebraMap R_36 (Polynomial ℚ)) with hA
  set B := b.asIdeal.map (algebraMap R_36 (Polynomial ℚ)) with hB
  set C' := c.asIdeal.map (algebraMap R_36 (Polynomial ℚ)) with hC
  have : A.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S36 _ _ a.isPrime hda
  have : B.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S36 _ _ b.isPrime hdb
  have : C'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S36 _ _ c.isPrime hdc
  have hAB : A < B :=
    map_lt_map a.isPrime b.isPrime hda hdb ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hab)
  have hBC : B < C' :=
    map_lt_map b.isPrime c.isPrime hdb hdc ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hbc)
  have h1 : (1 : ℕ∞) ≤ B.height := le_trans le_add_self (Ideal.height_add_one_le_of_lt_of_isPrime hAB)
  have h2 : (2 : ℕ∞) ≤ C'.height := by
    have := Ideal.height_add_one_le_of_lt_of_isPrime hBC
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ B.height + 1 := by gcongr
      _ ≤ C'.height := this
  have h3' : ((C'.height : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Polynomial ℚ) :=
    Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  rw [ringKrullDim_polynomial_rat] at h3'
  have : ((2 : ℕ∞) : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞) := le_trans (by exact_mod_cast h2) h3'
  norm_num at this

/-- `2 ≤ ringKrullDim (ℤ + xℚ[x])`, from the chain `0 ⊊ xℚ[x] ⊊ 2ℤ + xℚ[x]`. -/
theorem two_le_R_36_ringKrullDim : 2 ≤ ringKrullDim R_36 := by
  -- `M = ker`, and `P₂ = c⁻¹(2ℤ)`
  set P2 : Ideal R_36 := Ideal.comap R_36intCoeff (Ideal.span {(2 : ℤ)}) with hP2
  have : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  have : P2.IsPrime := Ideal.comap_isPrime _ _
  have : Mid.IsPrime := by
    rw [Mid, RingHom.ker_eq_comap_bot]
    exact Ideal.comap_isPrime _ _
  have hbotlt : (⊥ : Ideal R_36) < Mid :=
    bot_lt_iff_ne_bot.mpr (by rw [Mid]; exact R_36intCoeff_ker_ne_bot)
  have hMle : Mid ≤ P2 := by
    intro f hf
    rw [hP2, Ideal.mem_comap]
    rw [Mid, RingHom.mem_ker] at hf
    rw [hf]
    exact Ideal.zero_mem _
  have h2mem : ((2 : ℤ) : R_36) ∈ P2 := by
    rw [hP2, Ideal.mem_comap, map_intCast]
    exact Ideal.mem_span_singleton_self _
  have h2notmem : ((2 : ℤ) : R_36) ∉ Mid := by
    rw [Mid, RingHom.mem_ker, map_intCast]
    norm_num
  have hMlt : Mid < P2 := lt_of_le_of_ne hMle (fun h => h2notmem (h ▸ h2mem))
  have h1 : (1 : ℕ∞) ≤ Mid.height :=
    le_trans le_add_self (Ideal.height_add_one_le_of_lt_of_isPrime hbotlt)
  have h2 : (2 : ℕ∞) ≤ P2.height := by
    have := Ideal.height_add_one_le_of_lt_of_isPrime hMlt
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ Mid.height + 1 := by gcongr
      _ ≤ P2.height := this
  calc (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) := by norm_num
    _ ≤ ((P2.height : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast h2
    _ ≤ ringKrullDim R_36 := Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'

end R_36

end DartLean
