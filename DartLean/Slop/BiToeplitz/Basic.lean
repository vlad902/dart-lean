module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import DartLean.Slop.Framework.CountabilityTools

@[expose] public section

/-! # The bi-Toeplitz model, part 1: the moduli `χ_k`

This file starts the concrete model behind the counterexample to `MP_5 P_46` ("a finite product
of π-regular rings is π-regular" is **false**), answering the question of
P. V. Danchev and J. Šter, *Generalizing π-regular rings*, Taiwanese J. Math. **19**(6) (2015)
1577–1592, Example 3.3(2).

The construction works over a countable field `K`.  For each block
index `k` one picks a monic

  `χ_k = t ^ (k - deg L_k) * L_k`,   `deg χ_k = k`,

where `L_k` is monic, `4 · deg L_k ≤ k`, and every fixed nonzero polynomial `g` (in particular
`g = t`) satisfies `g ^ m ∣ L_k` for all large `k`, for every `m`.  The block `k` of the model is
`V_k = K[t]/(χ_k)`; see `DartLean/Slop/BiToeplitz/Operators.lean`.

The two "middle" vectors of the bad element are
`ξ_k = t ^ (h - deg L_k) * L_k` (degree `h = ⌊k/2⌋`) and
`ψ_k = t ^ (k - 1 - h - deg L_k) * L_k` (degree `k - 1 - h`); both are divisible by `L_k`, which
is what makes them "infinitely divisible" (decisive NOTES §4).

## Main declarations

* `ChiData K` — the data `L` with its three properties;
* `ChiData.χ`, `ChiData.monic_χ`, `ChiData.natDegree_χ`, `ChiData.eventually_dvd_χ`;
* `ChiData.ξ`, `ChiData.ψ`, their degrees, and `ChiData.eventually_degree_mul_ξ_lt` /
  `ChiData.eventually_degree_mul_ψ_lt` (`deg (ρ ξ_k), deg (ρ ψ_k) < k` eventually, `ρ` fixed);
* `ChiData.exists_of_countable` / `ChiData.ofCountable` — existence over any countable field: with
  an enumeration `e₀, e₁, …` of `K[X]` and `aᵢ` the monic normalization of `eᵢ` (or `1` if
  `eᵢ = 0`), put `P n = ∏_{i<n} aᵢ ^ n` and `L k = P (m k)`, `m k` the largest `n ≤ k` with
  `4 · deg P n ≤ k`.
-/

open Polynomial Filter

namespace DartLean

namespace BiToeplitz

variable {K : Type*} [Field K]

/-- **Data of the moduli `χ_k`.**  A family of monic polynomials `L k` with `4 · deg (L k) ≤ k`
such that every fixed nonzero polynomial, to every fixed power, divides `L k` for all large `k`. -/
structure ChiData (K : Type*) [Field K] where
  /-- The "divisible-by-everything" part `L_k` of `χ_k`. -/
  L : ℕ → K[X]
  monic : ∀ k, (L k).Monic
  four_mul_natDegree_le : ∀ k, 4 * (L k).natDegree ≤ k
  eventually_dvd : ∀ g : K[X], g ≠ 0 → ∀ m : ℕ, ∀ᶠ k in atTop, g ^ m ∣ L k

namespace ChiData

variable (C : ChiData K)

theorem natDegree_L_le_div_four (k : ℕ) : (C.L k).natDegree ≤ k / 4 := by
  have := C.four_mul_natDegree_le k; omega

theorem L_ne_zero (k : ℕ) : C.L k ≠ 0 := (C.monic k).ne_zero

/-- `χ_k = t ^ (k - deg L_k) * L_k`, monic of degree `k`. -/
noncomputable def χ (k : ℕ) : K[X] := X ^ (k - (C.L k).natDegree) * C.L k

theorem monic_χ (k : ℕ) : (C.χ k).Monic := (monic_X_pow _).mul (C.monic k)

theorem natDegree_χ (k : ℕ) : (C.χ k).natDegree = k := by
  have := C.four_mul_natDegree_le k
  rw [χ, (monic_X_pow _).natDegree_mul (C.monic k), natDegree_X_pow]; omega

theorem degree_χ (k : ℕ) : (C.χ k).degree = k := by
  rw [degree_eq_natDegree (C.monic_χ k).ne_zero, natDegree_χ]

theorem χ_ne_zero (k : ℕ) : C.χ k ≠ 0 := (C.monic_χ k).ne_zero

theorem L_dvd_χ (k : ℕ) : C.L k ∣ C.χ k := dvd_mul_left _ _

/-- Every fixed nonzero `g`, to every fixed power, divides `χ_k` for all large `k`. -/
theorem eventually_dvd_χ {g : K[X]} (hg : g ≠ 0) (m : ℕ) : ∀ᶠ k in atTop, g ^ m ∣ C.χ k :=
  (C.eventually_dvd g hg m).mono fun _ h => h.trans (C.L_dvd_χ _)

/-- `t`-adic valuation of `χ_k` tends to infinity. -/
theorem eventually_X_pow_dvd_χ (m : ℕ) : ∀ᶠ k in atTop, X ^ m ∣ C.χ k :=
  C.eventually_dvd_χ X_ne_zero m

/-! ### The middle vectors `ξ_k` and `ψ_k` -/

/-- `ξ_k = t ^ (⌊k/2⌋ - deg L_k) * L_k`, monic of degree `⌊k/2⌋`. -/
noncomputable def ξ (k : ℕ) : K[X] := X ^ (k / 2 - (C.L k).natDegree) * C.L k

/-- `ψ_k = t ^ (k - 1 - ⌊k/2⌋ - deg L_k) * L_k`, monic of degree `k - 1 - ⌊k/2⌋`. -/
noncomputable def ψ (k : ℕ) : K[X] := X ^ (k - 1 - k / 2 - (C.L k).natDegree) * C.L k

theorem monic_ξ (k : ℕ) : (C.ξ k).Monic := (monic_X_pow _).mul (C.monic k)

theorem monic_ψ (k : ℕ) : (C.ψ k).Monic := (monic_X_pow _).mul (C.monic k)

theorem natDegree_ξ (k : ℕ) : (C.ξ k).natDegree = k / 2 := by
  have := C.four_mul_natDegree_le k
  rw [ξ, (monic_X_pow _).natDegree_mul (C.monic k), natDegree_X_pow]; omega

theorem natDegree_ψ (k : ℕ) : (C.ψ k).natDegree = k - 1 - k / 2 := by
  have := C.four_mul_natDegree_le k
  rw [ψ, (monic_X_pow _).natDegree_mul (C.monic k), natDegree_X_pow]; omega

theorem natDegree_ξ_add_natDegree_ψ {k : ℕ} (hk : 0 < k) :
    (C.ξ k).natDegree + (C.ψ k).natDegree = k - 1 := by
  rw [natDegree_ξ, natDegree_ψ]; omega

theorem degree_ξ_lt {k : ℕ} (hk : 0 < k) : (C.ξ k).degree < k := by
  rw [degree_eq_natDegree (C.monic_ξ k).ne_zero, natDegree_ξ]; exact_mod_cast Nat.div_lt_self hk
    (by norm_num)

theorem degree_ψ_lt {k : ℕ} (hk : 0 < k) : (C.ψ k).degree < k := by
  rw [degree_eq_natDegree (C.monic_ψ k).ne_zero, natDegree_ψ]; exact_mod_cast (by omega : _ < k)

theorem L_dvd_ξ (k : ℕ) : C.L k ∣ C.ξ k := dvd_mul_left _ _

theorem L_dvd_ψ (k : ℕ) : C.L k ∣ C.ψ k := dvd_mul_left _ _

theorem eventually_dvd_ξ {g : K[X]} (hg : g ≠ 0) (m : ℕ) : ∀ᶠ k in atTop, g ^ m ∣ C.ξ k :=
  (C.eventually_dvd g hg m).mono fun _ h => h.trans (C.L_dvd_ξ _)

theorem eventually_dvd_ψ {g : K[X]} (hg : g ≠ 0) (m : ℕ) : ∀ᶠ k in atTop, g ^ m ∣ C.ψ k :=
  (C.eventually_dvd g hg m).mono fun _ h => h.trans (C.L_dvd_ψ _)

/-- For a fixed `ρ`, `deg (ρ ξ_k) < k` for all large `k` (so `m_g`, `D_g` act on `ρ ξ_k` without
reduction modulo `χ_k`). -/
theorem eventually_degree_mul_ξ_lt (ρ : K[X]) : ∀ᶠ k in atTop, (ρ * C.ξ k).degree < k := by
  refine eventually_atTop.2 ⟨2 * ρ.natDegree + 2, fun k hk => ?_⟩
  have h := natDegree_mul_le (p := ρ) (q := C.ξ k)
  rw [natDegree_ξ] at h
  exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : (ρ * C.ξ k).natDegree < k))

/-- For a fixed `ρ`, `deg (ρ ψ_k) < k` for all large `k`. -/
theorem eventually_degree_mul_ψ_lt (ρ : K[X]) : ∀ᶠ k in atTop, (ρ * C.ψ k).degree < k := by
  refine eventually_atTop.2 ⟨2 * ρ.natDegree + 2, fun k hk => ?_⟩
  have h := natDegree_mul_le (p := ρ) (q := C.ψ k)
  rw [natDegree_ψ] at h
  exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : (ρ * C.ψ k).natDegree < k))

end ChiData

/-! ### Existence over a countable field -/

section Existence

/-- The monic normalization of `p`, or `1` if `p = 0`. -/
noncomputable def monicPart (p : K[X]) : K[X] :=
  open Classical in if p = 0 then 1 else normalize p

theorem monic_monicPart (p : K[X]) : (monicPart p).Monic := by
  classical
  unfold monicPart; split_ifs with h
  · exact monic_one
  · exact monic_normalize h

theorem dvd_monicPart {p : K[X]} (hp : p ≠ 0) : p ∣ monicPart p := by
  classical
  simp only [monicPart, hp, ↓reduceIte]
  exact (normalize_associated p).symm.dvd

/-- `P e n = ∏_{i < n} (monicPart (e i)) ^ n`. -/
noncomputable def chiP (e : ℕ → K[X]) (n : ℕ) : K[X] :=
  ∏ i ∈ Finset.range n, monicPart (e i) ^ n

theorem monic_chiP (e : ℕ → K[X]) (n : ℕ) : (chiP e n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_monicPart _).pow n

theorem chiP_dvd_chiP (e : ℕ → K[X]) {a b : ℕ} (hab : a ≤ b) : chiP e a ∣ chiP e b :=
  (Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_dvd_pow _ hab).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hab))

/-- The largest `n ≤ k` with `4 · deg (P n) ≤ k`. -/
noncomputable def chiM (e : ℕ → K[X]) (k : ℕ) : ℕ :=
  open Classical in Nat.findGreatest (fun n => 4 * (chiP e n).natDegree ≤ k) k

variable [Countable K]

/-- **Existence of `χ` data over a countable field.** -/
theorem ChiData.exists_of_countable : Nonempty (ChiData K) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat K[X]
  refine ⟨⟨fun k => chiP e (chiM e k), fun k => monic_chiP e _, fun k => ?_, ?_⟩⟩
  · have := Nat.findGreatest_spec (P := fun n => 4 * (chiP e n).natDegree ≤ k) (Nat.zero_le k)
      (by simp [chiP])
    simpa [chiM] using this
  · intro g hg m
    obtain ⟨i, rfl⟩ := he g
    set n₀ := max (i + 1) m
    refine eventually_atTop.2 ⟨max n₀ (4 * (chiP e n₀).natDegree), fun k hk => ?_⟩
    have hn₀ : n₀ ≤ chiM e k :=
      Nat.le_findGreatest (le_of_max_le_left hk) (le_of_max_le_right hk)
    refine dvd_trans ?_ (chiP_dvd_chiP e hn₀)
    refine (pow_dvd_pow_of_dvd (dvd_monicPart hg) m).trans ?_
    refine (pow_dvd_pow _ (le_max_right (i + 1) m : m ≤ n₀)).trans ?_
    exact Finset.dvd_prod_of_mem (fun j => monicPart (e j) ^ n₀)
      (Finset.mem_range.2 (by omega : i < n₀))

/-- A chosen `ChiData` over a countable field. -/
noncomputable def ChiData.ofCountable (K : Type*) [Field K] [Countable K] : ChiData K :=
  Classical.choice ChiData.exists_of_countable

end Existence

end BiToeplitz

end DartLean
