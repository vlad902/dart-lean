module

public import DartLean.Slop.Dimension.ClassicalKrullChain
public import DartLean.Slop.OreExtension.SkewPolynomialKrullDimTwo

@[expose] public section

namespace DartLean

/-! # Classical Krull dimension `1` for `D[Y; σ]` with `σ` not surjective

Let `D` be a division ring and `σ` an endomorphism of `D` that is **not surjective** (it is
automatically injective).  Then the prime two-sided ideals of `R = D[Y; σ]` (`Y·a = σ(a)·Y`) are
exactly `0` and `K = R·Y = ker(f ↦ f(0))`, so `ringClassicalKrullDim R = 1`
(`ringClassicalKrullDim_eq_one_of_not_surjective`).

**Proof.**  Let `P ≠ 0` be prime and `u ∈ P` nonzero of minimal degree `n`, normalized to leading
coefficient `1`.  For `a ∈ D` the element `u·a − σⁿ(a)·u ∈ P` has degree `< n`, so it vanishes:
`uᵢ σⁱ(a) = σⁿ(a) uᵢ` for every `i`.  Likewise `Y·u − u·Y − c·u ∈ P` with
`c = σ(u_{n−1}) − u_{n−1}` vanishes: `σ(uⱼ) − uⱼ = c·u_{j+1}` and `c·u₀ = 0`.

* `u₀ = 0`: otherwise `σⁿ = (conjugation by u₀)` is surjective, hence so is `σ`.
* `c = 0`: otherwise `u₀ = 0` propagates to `u₁ = ⋯ = uₙ = 0`, against `uₙ = 1`.
* So every `uᵢ` is `σ`-fixed, and `uᵢ ≠ 0` for some `i < n` would give `σ^{n−i}(a) = uᵢ a uᵢ⁻¹`
  (cancel the injective `σⁱ`), making `σ` surjective.

Hence `u = Yⁿ ∈ P`, so `Y ∈ P` (`Y·r·Y^{m} = σ(r)·Y^{m+1}`), so `K ⊆ P`; and `P ⊆ K` since a
nonzero constant term would put a unit in `P`.  `K` is prime as `R/K ≅ D`.

For commutative `D` this is the familiar fact that the only ideals of `D[Y; σ]` are the `R·Yⁿ`;
the argument above shows the same for an arbitrary division ring `D`. -/

namespace SkewKrullOne

open TwoSidedIdeal SkewKrullTwo

variable {D : Type*} [DivisionRing D] [MulSemiringAction (Multiplicative ℕ) D]

local notation "σ" => (SkewPolynomial.φ : D →+* D)

/-- `Y`-ideal `K = ker (f ↦ f(0))`. -/
noncomputable def yIdeal : TwoSidedIdeal (SkewPolynomial D) :=
  TwoSidedIdeal.ker (SkewPolynomial.constantCoeffHom (R := D))

theorem mem_yIdeal {f : SkewPolynomial D} : f ∈ yIdeal ↔ f.coeff 0 = 0 := by
  rw [yIdeal, TwoSidedIdeal.mem_ker, SkewPolynomial.constantCoeffHom_apply]

theorem X_mem_yIdeal : (SkewPolynomial.X : SkewPolynomial D) ∈ yIdeal :=
  mem_yIdeal.mpr SkewPolynomial.coeff_X_zero

theorem isPrimeIdeal_yIdeal : IsPrimeIdeal (yIdeal : TwoSidedIdeal (SkewPolynomial D)) := by
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · have h1 : (1 : SkewPolynomial D) ∈ (yIdeal : TwoSidedIdeal (SkewPolynomial D)) := by
      rw [h]; exact (TwoSidedIdeal.one_mem_iff _).mpr rfl
    rw [mem_yIdeal, SkewPolynomial.coeff_one_zero] at h1
    exact one_ne_zero h1
  · have h := hab 1
    rw [mul_one, mem_yIdeal, ← SkewPolynomial.constantCoeffHom_apply, map_mul] at h
    simpa [mem_yIdeal] using mul_eq_zero.mp h

theorem coeff_mul_X_succ (f : SkewPolynomial D) (m : ℕ) :
    (f * SkewPolynomial.X).coeff (m + 1) = f.coeff m := by
  classical
  rw [DartLean.SkewPolynomial.coeff_mul, Finset.sum_eq_single (m, 1)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_antidiagonal] at hij
    have hj : j ≠ 1 := fun h => hne (by subst h; simp only [Prod.mk.injEq, and_true]; omega)
    simp [SkewPolynomial.coeff_X_of_ne_one hj]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h

theorem coeff_mul_X_zero (f : SkewPolynomial D) :
    (f * SkewPolynomial.X).coeff 0 = 0 := by
  rw [← SkewPolynomial.constantCoeffHom_apply, map_mul]
  simp

/-- A twisted conjugacy `v·σⁱ(a) = σⁿ(a)·v` with `v ≠ 0` fixed by `σⁱ` and `i < n` forces `σ` to
be surjective. -/
theorem surjective_of_twisted_conj {v : D} (hv : v ≠ 0) {i n : ℕ} (hin : i < n)
    (hfix : (⇑σ)^[i] v = v) (h : ∀ a, v * (⇑σ)^[i] a = (⇑σ)^[n] a * v) :
    Function.Surjective (⇑σ) := by
  have hinj : Function.Injective (⇑σ)^[i] := (RingHom.injective σ).iterate i
  have hsurj : Function.Surjective (⇑σ)^[n - i] := by
    intro b
    refine ⟨v⁻¹ * b * v, hinj ?_⟩
    have h1 := h (v⁻¹ * b * v)
    rw [← Function.iterate_add_apply, show i + (n - i) = n by omega]
    have hmap : ∀ x y : D, (⇑σ)^[i] (x * y) = (⇑σ)^[i] x * (⇑σ)^[i] y :=
      fun x y => by rw [← RingHom.coe_pow, map_mul]
    have hinv : (⇑σ)^[i] v⁻¹ = v⁻¹ := by
      rw [← RingHom.coe_pow, map_inv₀, RingHom.coe_pow, hfix]
    rw [hmap, hmap, hinv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hv, one_mul, hfix] at h1
    exact (mul_right_cancel₀ hv h1).symm
  obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
  rw [hk, Function.iterate_succ'] at hsurj
  exact hsurj.of_comp

/-- In a prime, `Yᵏ⁺¹ ∈ P` forces `Y ∈ P`. -/
theorem X_mem_of_X_pow_mem {P : TwoSidedIdeal (SkewPolynomial D)} (hP : IsPrimeIdeal P) :
    ∀ k : ℕ, SkewPolynomial.X ^ (k + 1) ∈ P → SkewPolynomial.X ∈ P
  | 0, h => by simpa using h
  | k + 1, h => by
    refine (hP.2 _ _ (forall_mul_mem_of_monomial fun j e => ?_)).elim id
      (X_mem_of_X_pow_mem hP k)
    have : SkewPolynomial.X * SkewPolynomial.monomial j e * SkewPolynomial.X ^ (k + 1)
        = SkewPolynomial.C (σ e) * SkewPolynomial.X ^ j * SkewPolynomial.X ^ (k + 1 + 1) := by
      rw [SkewPolynomial.X_mul_monomial, C_mul_X_pow,
        SkewPolynomial.monomial_mul_X_pow, SkewPolynomial.monomial_mul_X_pow,
        show j + 1 + (k + 1) = j + (k + 1 + 1) by omega]
    rw [this]
    exact P.mul_mem_left _ _ h

/-- A nonzero constant is a unit, so it lies in no proper ideal. -/
theorem C_notMem {P : TwoSidedIdeal (SkewPolynomial D)} (hP : IsPrimeIdeal P) {a : D}
    (ha : a ≠ 0) : SkewPolynomial.C a ∉ P := fun hC => by
  have h1 := P.mul_mem_left (SkewPolynomial.C a⁻¹) _ hC
  rw [← SkewPolynomial.C_mul, inv_mul_cancel₀ ha, SkewPolynomial.C_1] at h1
  exact hP.1 ((one_mem_iff P).mp h1)

/-- **Core step.**  If `u ∈ P` has top coefficient `1` in degree `k + 1` and `P` has no nonzero
element of degree `< k + 1`, then `u = Y^{k+1}`, so `Y ∈ P`. -/
theorem X_mem_of_min (hns : ¬ Function.Surjective (⇑σ)) {P : TwoSidedIdeal (SkewPolynomial D)}
    (hP : IsPrimeIdeal P) {u : SkewPolynomial D} (huP : u ∈ P) {k : ℕ}
    (hu_top : u.coeff (k + 1) = 1) (hu_hi : ∀ m, k + 1 < m → u.coeff m = 0)
    (hmin : ∀ g ∈ P, (∀ m, k + 1 ≤ m → g.coeff m = 0) → g = 0) :
    SkewPolynomial.X ∈ P := by
  -- step A: `uᵢ σⁱ(a) = σⁿ(a) uᵢ`
  have hA : ∀ a i, u.coeff i * (⇑σ)^[i] a = (⇑σ)^[k + 1] a * u.coeff i := by
    intro a i
    have hgc : ∀ i, (u * SkewPolynomial.C a - SkewPolynomial.C ((⇑σ)^[k + 1] a) * u).coeff i
        = u.coeff i * (⇑σ)^[i] a - (⇑σ)^[k + 1] a * u.coeff i := fun i => by
      rw [SkewPolynomial.coeff_sub, DartLean.SkewPolynomial.coeff_mul_C, SkewPolynomial.coeff_C_mul]
    have hg0 := hmin _ (P.sub_mem (P.mul_mem_right _ _ huP) (P.mul_mem_left _ _ huP))
      fun m hm => by
        rw [hgc]
        rcases hm.eq_or_lt with rfl | hm
        · rw [hu_top, one_mul, mul_one, sub_self]
        · rw [hu_hi m hm, zero_mul, mul_zero, sub_self]
    have := hgc i
    rw [hg0, SkewPolynomial.coeff_zero] at this
    exact sub_eq_zero.mp this.symm
  -- step B: `σ(uⱼ) − uⱼ = c·u_{j+1}` and `c·u₀ = 0`
  set c := σ (u.coeff k) - u.coeff k with hc
  have hgc : ∀ j, (SkewPolynomial.X * u - u * SkewPolynomial.X - SkewPolynomial.C c * u).coeff
      (j + 1) = σ (u.coeff j) - u.coeff j - c * u.coeff (j + 1) := fun j => by
    rw [SkewPolynomial.coeff_sub, SkewPolynomial.coeff_sub, coeff_mul_X_succ,
      SkewPolynomial.coeff_C_mul, ← SkewPolynomial.monomial_one_one_eq_X, add_comm j 1,
      SkewPolynomial.coeff_monomial_mul_add, one_mul, Function.iterate_one, add_comm 1 j]
  have hg0 := hmin _ (P.sub_mem (P.sub_mem (P.mul_mem_left _ _ huP)
      (P.mul_mem_right _ _ huP)) (P.mul_mem_left _ _ huP)) fun m hm => by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [hgc]
    rcases (show k ≤ j by omega).eq_or_lt with rfl | hj
    · rw [hu_top, mul_one, hc, sub_self]
    · rw [hu_hi (j + 1) (by omega), mul_zero, sub_zero]
      rcases (show k + 1 ≤ j by omega).eq_or_lt with rfl | hj'
      · rw [hu_top, map_one, sub_self]
      · rw [hu_hi j hj', map_zero, sub_self]
  have hB : ∀ j, σ (u.coeff j) - u.coeff j = c * u.coeff (j + 1) := fun j => by
    have := hgc j
    rw [hg0, SkewPolynomial.coeff_zero] at this
    exact sub_eq_zero.mp this.symm
  -- `u₀ = 0`
  have hu0 : u.coeff 0 = 0 := by
    by_contra h0
    exact hns (surjective_of_twisted_conj h0 (i := 0) (by omega) rfl (hA · 0))
  -- `c = 0`
  have hc0 : c = 0 := by
    by_contra hc0
    have : ∀ j, u.coeff j = 0 := by
      intro j
      induction j with
      | zero => exact hu0
      | succ j ih =>
        have := hB j
        rw [ih, map_zero, sub_zero] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hc0
    exact one_ne_zero (hu_top ▸ this (k + 1))
  -- every coefficient below `k + 1` vanishes
  have hlow : ∀ i, i < k + 1 → u.coeff i = 0 := by
    intro i hi
    by_contra hi0
    have hfix1 : σ (u.coeff i) = u.coeff i := by
      have := hB i; rw [hc0, zero_mul] at this; exact sub_eq_zero.mp this
    exact hns (surjective_of_twisted_conj hi0 hi (Function.iterate_fixed hfix1 i) (hA · i))
  have hXn : u = SkewPolynomial.X ^ (k + 1) := by
    ext i
    rw [SkewKrullTwo.coeff_X_pow]
    rcases lt_trichotomy i (k + 1) with h | rfl | h
    · rw [hlow i h, ite_eq_right_iff.mpr (by omega)]
    · rw [hu_top, ite_eq_left_iff.mpr (by omega)]
    · rw [hu_hi i h, ite_eq_right_iff.mpr (by omega)]
  exact X_mem_of_X_pow_mem hP k (hXn ▸ huP)

/-- **Every nonzero prime of `D[Y; σ]` is `K = R·Y`** when `σ` is not surjective. -/
theorem eq_yIdeal (hns : ¬ Function.Surjective (⇑σ)) {P : TwoSidedIdeal (SkewPolynomial D)}
    (hP : IsPrimeIdeal P) (hP0 : P ≠ ⊥) : P = yIdeal := by
  classical
  have hex : ∃ n, ∃ f ∈ P, f ≠ 0 ∧ SkewPolynomial.natDegree f = n := by
    obtain ⟨f, hf, hf0⟩ : ∃ f ∈ P, f ≠ 0 := by
      by_contra! h
      exact hP0 (TwoSidedIdeal.ext fun f => ⟨fun hf => (TwoSidedIdeal.mem_bot _).mpr (h f hf),
        fun hf => by rw [(TwoSidedIdeal.mem_bot _).mp hf]; exact P.zero_mem⟩)
    exact ⟨_, f, hf, hf0, rfl⟩
  obtain ⟨f, hfP, hf0, hfn⟩ := Nat.find_spec hex
  have hmin : ∀ g ∈ P, (∀ m, Nat.find hex ≤ m → g.coeff m = 0) → g = 0 := by
    intro g hgP hg
    by_contra hg0
    exact Nat.find_min hex (SkewPolynomial.natDegree_lt_of_forall_coeff_eq_zero hg0 hg)
      ⟨g, hgP, hg0, rfl⟩
  generalize Nat.find hex = n at hfn hmin
  have hlc : f.coeff n ≠ 0 := by
    rw [← hfn]; exact SkewPolynomial.leadingCoeff_ne_zero hf0
  have hX : SkewPolynomial.X ∈ P := by
    rcases n with _ | k
    · exact absurd (SkewPolynomial.eq_C_of_natDegree_eq_zero hfn ▸ hfP) (C_notMem hP hlc)
    · refine X_mem_of_min hns hP (u := SkewPolynomial.C (f.coeff (k + 1))⁻¹ * f)
        (P.mul_mem_left _ _ hfP) ?_ (fun m hm => ?_) hmin
      · rw [SkewPolynomial.coeff_C_mul, inv_mul_cancel₀ hlc]
      · rw [SkewPolynomial.coeff_C_mul,
          SkewPolynomial.coeff_eq_zero_of_natDegree_lt
            (show SkewPolynomial.natDegree f < m by omega), mul_zero]
  -- `K ≤ P`
  have hKP : ∀ f ∈ yIdeal, f ∈ P := by
    intro f hf
    refine mem_of_monomial_mem fun m => ?_
    rcases m with _ | m
    · rw [mem_yIdeal.mp hf, SkewPolynomial.monomial_zero_right]; exact P.zero_mem
    · rw [← SkewPolynomial.monomial_mul_X]; exact P.mul_mem_left _ _ hX
  refine TwoSidedIdeal.ext fun f => ⟨fun hf => ?_, hKP f⟩
  rw [mem_yIdeal]
  by_contra h0
  have hfc : f - SkewPolynomial.C (f.coeff 0) ∈ P :=
    hKP _ (mem_yIdeal.mpr (by rw [SkewPolynomial.coeff_sub, SkewPolynomial.coeff_C_zero, sub_self]))
  have hC : SkewPolynomial.C (f.coeff 0) ∈ P := by
    have := P.sub_mem hf hfc; rwa [sub_sub_cancel] at this
  exact C_notMem hP h0 hC

/-- **`ringClassicalKrullDim D[Y; σ] = 1`** for a division ring `D` and a non-surjective `σ`. -/
theorem ringClassicalKrullDim_eq_one_of_not_surjective (hns : ¬ Function.Surjective (⇑σ)) :
    ringClassicalKrullDim (SkewPolynomial D) = 1 := by
  have := SkewPolynomial.noZeroDivisors_of_injective (R := D) (RingHom.injective σ)
  have hlt : (⊥ : TwoSidedIdeal (SkewPolynomial D)) < yIdeal := by
    refine lt_of_le_of_ne bot_le fun h => ?_
    have hX := (X_mem_yIdeal (D := D))
    rw [← h, TwoSidedIdeal.mem_bot] at hX
    have h1 := congrArg (fun p : SkewPolynomial D => p.coeff 1) hX
    simp only [SkewPolynomial.coeff_X_one, SkewPolynomial.coeff_zero] at h1
    exact one_ne_zero h1
  have := ringClassicalKrullDim_eq_of_primes_chain (A := SkewPolynomial D) (n := 1)
    (![⊥, yIdeal] : Fin (1 + 1) → TwoSidedIdeal (SkewPolynomial D))
    (fun a b hab => by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simpa using hlt)
    (fun i => by
      fin_cases i
      · exact isPrimeIdeal_bot
      · exact isPrimeIdeal_yIdeal)
    (fun P hP => by
      by_cases hP0 : P = ⊥
      · exact ⟨0, by simpa using hP0⟩
      · exact ⟨1, by simpa using eq_yIdeal hns hP hP0⟩)
  exact_mod_cast this

end SkewKrullOne

end DartLean
