module

public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Rings.R_148.Witness
public import DartLean.Slop.Rings.R_158.KillMaps
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # `RING_000148` is not left Ore (`PROP_000094`)

`s = 1 + Y` is regular (look at top coefficients).
Mathlib's Ore condition (`OreSet.ore_eq`) gives `s' x₀ = r' (1 + Y)` with `s'` regular.  In
coefficients: `s'₀ x₀ = r'₀` and `s'ₖ xₖ = r'ₖ + r'ₖ₋₁`.  Killing every variable but `x_j`
(`piS {j}`, into the domain `ℚ[xᵢ]`) and telescoping gives `ψ(s'_j) x_j = ± ψ(r'_K) = 0` for `K`
beyond the degree of `r'`, so every `s'_j` has zero constant term.  Then `s'` is a zero divisor:
with all variables of (lifts of) its coefficients in `[-B, B]`, a progression-free `W` with
`j, j + d, j + 2d` for every `|j| ≤ B + N` gives `s' · x^W = 0` (`s'ₖ σᵏ(x^W) = 0` because
`σᵏ(x^W) = x^{W+k}`), contradicting regularity. -/

namespace R_148

local notation "φ" => ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)

open DartLean.SkewPolynomial

theorem coeff_one_add_X (n : ℕ) :
    (1 + SkewPolynomial.X : SkewPolynomial R_158).coeff n = if n = 0 ∨ n = 1 then 1 else 0 := by
  rw [SkewPolynomial.coeff_add, SkewPolynomial.coeff_one, SkewPolynomial.coeff_X]
  rcases Nat.lt_trichotomy n 1 with h | rfl | h
  · obtain rfl : n = 0 := by omega
    simp
  · simp
  · simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show (0 : ℕ) ≠ n by omega,
      show (1 : ℕ) ≠ n by omega]

theorem natDegree_one_add_X : natDegree (1 + SkewPolynomial.X : SkewPolynomial R_158) = 1 := by
  refine le_antisymm (natDegree_le_iff.mpr fun m hm => ?_) (le_natDegree_of_ne_zero ?_)
  · rw [coeff_one_add_X, ite_eq_right (by omega)]
  · rw [coeff_one_add_X, ite_eq_left (Or.inr rfl)]
    exact one_ne_zero

theorem leadingCoeff_one_add_X : leadingCoeff (1 + SkewPolynomial.X : SkewPolynomial R_158) = 1 := by
  rw [leadingCoeff, natDegree_one_add_X, coeff_one_add_X, ite_eq_left (Or.inr rfl)]

theorem one_add_X_mem : (1 + SkewPolynomial.X : SkewPolynomial R_158) ∈
    nonZeroDivisors (SkewPolynomial R_158) := by
  refine mem_nonZeroDivisors_iff.mpr ⟨fun f hf => ?_, fun f hf => ?_⟩
  · by_contra hf0
    have key := coeff_natDegree_add_mul (1 + SkewPolynomial.X : SkewPolynomial R_158) f
    rw [hf, SkewPolynomial.coeff_zero, leadingCoeff_one_add_X, one_mul, natDegree_one_add_X] at key
    exact leadingCoeff_ne_zero hf0 ((phi_iterate_eq_zero_iff 1 _).mp key.symm)
  · by_contra hf0
    have key := coeff_natDegree_add_mul f (1 + SkewPolynomial.X : SkewPolynomial R_158)
    rw [hf, SkewPolynomial.coeff_zero, leadingCoeff_one_add_X,
      Function.iterate_fixed (map_one (SkewPolynomial.φ : R_158 →+* R_158)), mul_one] at key
    exact leadingCoeff_ne_zero hf0 key.symm

theorem progressionFree_singleton (j : ℤ) : ProgressionFree ({j} : Set ℤ) := by
  rintro z a ha ⟨h1, h2, h3⟩
  simp only [Set.mem_singleton_iff] at h1 h2 h3
  omega

/-- **Telescoping.**  If `s' x₀ = r' (1 + Y)` then every coefficient of `s'` has zero constant
term. -/
theorem constantCoeff_eq_zero_of_ore {s' r' : SkewPolynomial R_158}
    (h : s' * SkewPolynomial.C (R_158.x 0) = r' * (1 + SkewPolynomial.X)) (j : ℕ) :
    constantCoeffQuot (s'.coeff j) = 0 := by
  set ψ := R_158.piS ({(j : ℤ)} : Set ℤ) (progressionFree_singleton j)
  have hψx : ∀ i : ℕ, ψ (R_158.x i) = if i = j then MvPolynomial.X (j : ℤ) else 0 := by
    intro i
    split_ifs with hij
    · subst hij
      exact R_158.piS_x_of_mem _ rfl
    · exact R_158.piS_x_of_notMem _ (by simpa using hij)
  -- the coefficient identities
  have hcoef : ∀ k : ℕ, (s' * SkewPolynomial.C (R_158.x 0)).coeff k = s'.coeff k * R_158.x k := by
    intro k
    rw [coeff_mul_C, phi_iter_x, zero_add]
  have hX0 : (r' * SkewPolynomial.X).coeff 0 = 0 := by
    have := congrArg (fun p => p) (map_mul constantCoeffHom r' SkewPolynomial.X)
    simpa using this
  have hXs : ∀ k : ℕ, (r' * SkewPolynomial.X).coeff (k + 1) = r'.coeff k := by
    intro k
    rw [← SkewPolynomial.monomial_one_one_eq_X, coeff_mul_monomial_add,
      Function.iterate_fixed (map_one (SkewPolynomial.φ : R_158 →+* R_158)), mul_one]
  have E0 : s'.coeff 0 * R_158.x 0 = r'.coeff 0 := by
    have h0 := hcoef 0
    rw [Nat.cast_zero] at h0
    rw [← h0, h, mul_add, mul_one, SkewPolynomial.coeff_add, hX0, add_zero]
  have Es : ∀ k : ℕ, s'.coeff (k + 1) * R_158.x (k + 1 : ℕ) = r'.coeff (k + 1) + r'.coeff k := by
    intro k
    rw [← hcoef, h, mul_add, mul_one, SkewPolynomial.coeff_add, hXs]
  -- the telescoped values
  set c : ℕ → MvPolynomial ℤ ℚ := fun k => ψ (r'.coeff k)
  have hc : ∀ k, c k = if k < j then 0 else (-1) ^ (k - j) * (ψ (s'.coeff j) * X (j : ℤ)) := by
    intro k
    induction k with
    | zero =>
        have := congrArg ψ E0
        rw [map_mul, show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl, hψx] at this
        simp only [c, ← this]
        rcases Nat.eq_zero_or_pos j with hj | hj
        · subst hj
          simp
        · simp [hj, show (0 : ℕ) ≠ j by omega]
    | succ k ih =>
        have := congrArg ψ (Es k)
        rw [map_mul, hψx, map_add] at this
        have e : c (k + 1) = (if k + 1 = j then ψ (s'.coeff (k + 1)) * X (j : ℤ) else 0) - c k := by
          simp only [c]
          split_ifs at this ⊢ with h1
          · linear_combination -this
          · rw [mul_zero] at this
            linear_combination -this
        rw [e, ih]
        by_cases h1 : k + 1 = j
        · subst h1
          simp
        · by_cases h2 : k < j
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (show k + 1 < j by omega), sub_zero]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega),
              show k + 1 - j = (k - j) + 1 by omega, pow_succ]
            ring
  set K := natDegree r' + j + 1
  have hK := hc K
  rw [ite_eq_right (by omega)] at hK
  have hr'K : c K = 0 := by
    simp only [c]
    rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  rw [hr'K] at hK
  have h1 : ψ (s'.coeff j) * X (j : ℤ) = 0 := by
    rcases mul_eq_zero.mp hK.symm with h | h
    · exact absurd h (pow_ne_zero _ (by norm_num))
    · exact h
  have h2 : ψ (s'.coeff j) = 0 := (mul_eq_zero.mp h1).resolve_right (X_ne_zero _)
  rw [← R_158.constantCoeff_piS _ (progressionFree_singleton j), h2, map_zero]

theorem phi_iter_monoT_indW (n : ℕ) (W : Finset ℤ) :
    φ^[n] (monoT (indW W)) = monoT (indW (W.image (· + (n : ℤ)))) := by
  rw [monoT, phi_iterate_mk, rename_monomial, mapDomain_indW, monoT]

end R_148

open R_148 DartLean.SkewPolynomial in
/-- **`RING_000148` is not left Ore** (`PROP_000094`, `lacks:2`): the Ore condition fails for
`x₀` and the regular element `1 + Y`. -/
@[dart_ring_property]
theorem not_P_94_left_R_148 : ¬ P_94.left R_148 := by
  rintro ⟨inst⟩
  let _ : OreLocalization.OreSet (nonZeroDivisors (SkewPolynomial R_158)) := inst
  set s0 : nonZeroDivisors (SkewPolynomial R_158) := ⟨_, one_add_X_mem⟩
  have hore := OreLocalization.ore_eq (SkewPolynomial.C (R_158.x 0)) s0
  set s' : SkewPolynomial R_158 := (OreLocalization.oreDenom (SkewPolynomial.C (R_158.x 0)) s0 :
    SkewPolynomial R_158)
  have hs'reg := (OreLocalization.oreDenom (SkewPolynomial.C (R_158.x 0)) s0).property
  have hcc := constantCoeff_eq_zero_of_ore hore
  -- bounds on the variables of lifts of the coefficients of `s'`
  choose g hg using fun t : R_158 => R_158.mk_surjective t
  set N := natDegree s'
  set B : ℕ := (Finset.range (N + 1)).sup fun k => (g (s'.coeff k)).vars.sup Int.natAbs
  obtain ⟨W, hWpf, hW⟩ := exists_witness (B + N)
  set w := monoT (indW W)
  have hw0 : SkewPolynomial.C w ≠ 0 := by
    rw [Ne, SkewPolynomial.C_eq_zero]
    exact monoT_ne_zero (progFree_indW hWpf)
  refine hw0 ((mem_nonZeroDivisors_iff.mp hs'reg).1 _ ?_)
  refine eq_zero_of_forall_coeff_eq_zero fun k => ?_
  rw [coeff_mul_C]
  by_cases hk : N < k
  · rw [coeff_eq_zero_of_natDegree_lt hk, zero_mul]
  rw [phi_iter_monoT_indW, ← hg (s'.coeff k)]
  refine mk_mul_monoT_indW_eq_zero ?_ fun p hp => ?_
  · rw [← constantCoeffQuot_mk, hg]
    exact hcc k
  · have hpB : p.natAbs ≤ B := by
      have h1 : p.natAbs ≤ (g (s'.coeff k)).vars.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hp
      have h2 : (g (s'.coeff k)).vars.sup Int.natAbs ≤ B :=
        Finset.le_sup (f := fun k => (g (s'.coeff k)).vars.sup Int.natAbs)
          (Finset.mem_range.mpr (by omega))
      omega
    obtain ⟨d, hd, h1, h2⟩ := hW (p - k) (by rw [abs_le]; push_cast; omega)
    refine ⟨d, hd, Finset.mem_image.mpr ⟨_, h1, by ring⟩, Finset.mem_image.mpr ⟨_, h2, by ring⟩⟩

end DartLean
