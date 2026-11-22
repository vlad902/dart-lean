module

public import DartLean.Slop.Rings.R_117.Def
public import DartLean.Slop.Excellence.KummerUnionN2
public import DartLean.Slop.Valuation.PruferIntegralClosure
public import DartLean.Slop.RingProperties.P_153.Def
public import DartLean.Slop.Rings.R_117.RatGroupAlgebraLevels
public import DartLean.Slop.RingProperties.P_27.Def
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-! # `R_117`: ring-property facts

Proofs of `P_m` facts about `R_117` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `RING_000117` (`ℚ[ℚ]`) is **commutative** (`PROP_000001`, recorded `true`). -/
@[dart_ring_property]
theorem P_1_R_117 : P_1 R_117 := by
  dsimp [P_1, R_117]
  infer_instance

end

section

open Real AddMonoidAlgebra

/-! ### `RING_000117 = ℚ[ℚ]` does **not** have stable range 1 (`PROP_000027`)

With `s = x^{1/2}`, `a = 1 + s`, `b = 2 - x`: `(s - 1)a + b = 1`.  If
`a + yb` were a unit it would be a monomial `c x^q` (units of `ℚ[ℚ]` are trivial,
`OrderedGroupAlgebra.exists_single_of_isUnit`).  Apply `φ : x^q ↦ 2^q ∈ ℝ`: `φ(b) = 0`, so
`1 + √2 = c 2^q`, and raising to the power `n = den q` gives `(1 + √2)^n = cⁿ 2^{num q} ∈ ℚ`.  But
`(1 + √2)^n = A + B√2` with `A, B ∈ ℕ`, `B ≥ 1`, which is irrational. -/

namespace R_117.SR1

/-- The character `q ↦ 2^q` of `(ℚ, +)` in `ℝ^×`. -/
noncomputable def chi2 : Multiplicative ℚ →* ℝ where
  toFun q := (2 : ℝ) ^ (((Multiplicative.toAdd q : ℚ)) : ℝ)
  map_one' := by simp
  map_mul' q r := by
    simp only [toAdd_mul, Rat.cast_add]
    exact Real.rpow_add (by norm_num) _ _

/-- `φ : ℚ[ℚ] → ℝ`, `x^q ↦ 2^q`. -/
noncomputable def phi : AddMonoidAlgebra ℚ ℚ →ₐ[ℚ] ℝ := AddMonoidAlgebra.lift ℚ ℝ ℚ chi2

theorem phi_single (q c : ℚ) : phi (single q c) = (c : ℝ) * (2 : ℝ) ^ (q : ℝ) := by
  simp [phi, chi2, Rat.smul_def]

theorem exists_nat_sqrt_two {n : ℕ} (hn : 1 ≤ n) :
    ∃ A B : ℕ, 1 ≤ B ∧ (1 + √2) ^ n = A + B * √2 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, 1, le_rfl, by simp⟩
  | succ n hn ih =>
    obtain ⟨A, B, hB, h⟩ := ih
    refine ⟨A + 2 * B, A + B, by omega, ?_⟩
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [pow_succ, h]
    push_cast
    linear_combination (B : ℝ) * h2

theorem pow_ne_rat {n : ℕ} (hn : 1 ≤ n) (r : ℚ) : (1 + √2) ^ n ≠ r := by
  obtain ⟨A, B, hB, h⟩ := exists_nat_sqrt_two hn
  intro hr
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  refine irrational_sqrt_two ⟨(r - A) / B, ?_⟩
  push_cast
  field_simp
  linarith

end R_117.SR1

open R_117.SR1 in
/-- `RING_000117` (`ℚ[ℚ]`) **lacks** `PROP_000027` (stable range 1). -/
@[dart_ring_property]
theorem not_P_27_R_117 : ¬ P_27 R_117 := by
  intro h0
  have h : ∀ a b x : AddMonoidAlgebra ℚ ℚ, x * a + b = 1 → ∃ y, IsUnit (a + y * b) := h0
  set s : AddMonoidAlgebra ℚ ℚ := single (1 / 2) 1 with hs
  have hss : s * s = single 1 1 := by
    rw [hs, single_mul_single]; norm_num
  obtain ⟨y, hy⟩ := h (1 + s) (2 - single 1 1) (s - 1) (by linear_combination hss)
  obtain ⟨g, c, hc, hu⟩ := OrderedGroupAlgebra.exists_single_of_isUnit (R := ℚ) (A := ℚ) hy
  have hφ := congrArg phi hu
  rw [map_add, map_add, map_mul, map_sub, map_one, map_ofNat, phi_single, phi_single,
    phi_single] at hφ
  simp only [Rat.cast_one, one_mul, Real.rpow_one, sub_self, mul_zero, add_zero] at hφ
  -- `hφ : 1 + 2 ^ (1/2) = c * 2 ^ g`
  have hsq : (2 : ℝ) ^ (((1 / 2 : ℚ)) : ℝ) = √2 := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [hsq] at hφ
  have hpow : (1 + √2) ^ g.den = ((c ^ g.den * (2 : ℚ) ^ g.num : ℚ) : ℝ) := by
    rw [hφ, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (g : ℝ)), ← Real.rpow_mul (by norm_num)]
    have hg : (g : ℝ) * (g.den : ℝ) = (g.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num g
    rw [hg, Real.rpow_intCast]
    push_cast
    ring
  exact pow_ne_rat (Rat.den_pos g) _ hpow

end

noncomputable section

/-! ### `RING_000117` (`ℚ[ℚ]`) is N-2 (`PROP_000138`)

`D = ℚ[ℚ]` is integral over `B = ℚ[x^{±1}]` (a Laurent polynomial ring, N-2 as a localization of
`ℚ[X]`), and every finite subset of `D` lies in `B[x^{1/N}]` for some `N`, where
`(x^{1/N})^N = x` is a unit of `B` and `N` is invertible. So `KummerN2.isN2_of_kummer` applies:
the étale (Kummer) steps `B[x^{1/N}] ⊆ B[x^{1/NK}]` do not enlarge the integral closure beyond
`D · C₀`, `C₀` the integral closure of `B` in `Frac(B)(θ)` for a primitive element `θ`. -/


namespace R_117

open AddMonoidAlgebra

/-- `B = ℚ[x^{±1}]`. -/
abbrev B : Type := LaurentPolynomial ℚ

/-- `D = ℚ[ℚ]`. -/
abbrev D : Type := AddMonoidAlgebra ℚ ℚ

/-- `x^n ↦ x^n`. -/
def φ : B →+* D := mapDomainRingHom ℚ (Int.castAddHom ℚ)

theorem φ_single (n : ℤ) (c : ℚ) : φ (single n c) = single (n : ℚ) c := by
  rw [φ, mapDomainRingHom_apply, mapDomain_single]
  rfl

instance instAlgebra : Algebra B D := φ.toAlgebra

theorem algebraMap_single (n : ℤ) (c : ℚ) :
    algebraMap B D (single n c) = single (n : ℚ) c := φ_single n c

instance : FaithfulSMul B D := (faithfulSMul_iff_algebraMap_injective B D).mpr
  (AddMonoidAlgebra.mapDomain_injective Int.cast_injective)

instance : CharZero D := charZero_of_injective_algebraMap (algebraMap ℚ D).injective

theorem isIntegral_single (q c : ℚ) : IsIntegral B (single q c : D) := by
  refine ⟨Polynomial.X ^ q.den - Polynomial.C (single q.num (c ^ q.den)),
    Polynomial.monic_X_pow_sub_C _ q.den_ne_zero, ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, algebraMap_single,
    single_pow, sub_eq_zero]
  congr 1
  rw [nsmul_eq_mul, mul_comm]
  exact_mod_cast Rat.mul_den_eq_num q

instance : Algebra.IsIntegral B D := ⟨fun d => by
  induction d using AddMonoidAlgebra.induction_linear with
  | zero => exact isIntegral_zero
  | add x y hx hy => exact hx.add hy
  | single q c => exact isIntegral_single q c⟩

theorem isN2_B : IsN2 B := by
  have h1 : IsN2 (Polynomial ℚ) := isN2_of_charZero (Polynomial ℚ)
  have : IsDomain (Localization (Submonoid.powers (Polynomial.X : Polynomial ℚ))) :=
    IsLocalization.isDomain_localization
      (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  have h2 := h1.localization (Submonoid.powers (Polynomial.X : Polynomial ℚ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  exact h2.of_ringEquiv (IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial ℚ))
    (Localization (Submonoid.powers (Polynomial.X : Polynomial ℚ))) B).toRingEquiv

/-- `x^{m/N} ∈ B[x^{1/N}]`. -/
theorem single_mem_adjoin {N : ℕ} (hN : 0 < N) (m : ℤ) (c : ℚ) :
    (single ((m : ℚ) / N) c : D) ∈ Algebra.adjoin B {(single (1 / (N : ℚ)) 1 : D)} := by
  have hr : 0 ≤ m % N := Int.emod_nonneg _ (by exact_mod_cast hN.ne')
  have hdecomp : (single ((m : ℚ) / N) c : D) =
      algebraMap B D (single (m / N) c) * (single (1 / (N : ℚ)) 1 : D) ^ (m % N).toNat := by
    rw [algebraMap_single, single_pow, single_mul_single, one_pow, mul_one]
    congr 1
    have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : ((m % N).toNat : ℚ) = ((m % (N : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hr
    rw [nsmul_eq_mul, h1]
    field_simp
    have := Int.mul_ediv_add_emod m N
    exact_mod_cast (by linarith : (m : ℤ) = N * (m / N) + m % N)
  rw [hdecomp]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _)

theorem isN2_D : IsN2 D := by
  classical
  refine KummerN2.isN2_of_kummer isN2_B fun S => ?_
  set N : ℕ := ∏ d ∈ S, ∏ q ∈ d.coeff.support, q.den
  have hN : 0 < N := Finset.prod_pos fun d _ => Finset.prod_pos fun q _ => q.den_pos
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨single (1 / (N : ℚ)) 1, N, single 1 1, ?_, ?_, ?_, fun d hd => ⟨0, ?_⟩⟩
  · refine IsUnit.of_mul_eq_one (single (-1) 1) ?_
    rw [single_mul_single, mul_one, add_neg_cancel, ← one_def]
  · have : (N : B) = algebraMap ℚ B (N : ℚ) := by simp
    rw [this]
    exact (isUnit_iff_ne_zero.mpr hNq).map _
  · rw [single_pow, one_pow, algebraMap_single, nsmul_eq_mul]
    congr 1
    field_simp
    simp
  · rw [pow_zero, one_mul]
    -- every exponent of `d` is `m / N`
    have hd' : ∀ q ∈ d.coeff.support, ∃ m : ℤ, q = (m : ℚ) / N := by
      intro q hq
      have hdvd : q.den ∣ N := (Finset.dvd_prod_of_mem _ hq).trans
        (Finset.dvd_prod_of_mem (fun d => ∏ q ∈ d.coeff.support, q.den) hd)
      obtain ⟨t, ht⟩ := hdvd
      have ht0 : (t : ℚ) ≠ 0 := by
        rintro h
        rw [show t = 0 by exact_mod_cast h, mul_zero] at ht
        exact hN.ne' ht
      refine ⟨q.num * t, ?_⟩
      rw [ht]
      push_cast
      rw [mul_div_mul_right _ _ ht0]
      exact (Rat.num_div_den q).symm
    rw [← AddMonoidAlgebra.sum_coeff_single d, Finsupp.sum]
    refine Subalgebra.sum_mem _ fun q hq => ?_
    obtain ⟨m, rfl⟩ := hd' q hq
    exact single_mem_adjoin hN m _

end R_117

/-- `RING_000117 × PROP_000138`: **`ℚ[ℚ]` is N-2.** -/
@[dart_ring_property]
theorem P_138_R_117 : P_138 R_117 :=
  InfPolyN2.P_138_of_isN2 (R := AddMonoidAlgebra ℚ ℚ) R_117.isN2_D

end

section

/-! ### `RING_000117` (`ℚ[ℚ]`) is an almost Dedekind domain (`PROP_000153`)

DART records `PROP_000153` (almost Dedekind: every localization at a maximal ideal is a discrete
valuation ring) as **true** for `RING_000117`, the group algebra `ℚ[ℚ]`.  This is correct — and
characteristic zero is essential: `𝔽_p[ℚ]` is a one-dimensional Bézout domain whose localizations
are rank-one valuation rings with value group `ℤ[1/p]`, hence *not* discrete.

The proof is `R_117.isDiscreteValuationRing_atPrime`
(`DartLean/Slop/Rings/R_117/RatGroupAlgebraLevels.lean`).  Sketch: write `ℚ[ℚ] = ⋃_N ℚ[(1/N)ℤ]` using that
every monomial `x^q` is a unit, so each element is a monomial times an element of the image of
`levelX N : ℚ[X] → ℚ[ℚ]`, `X ↦ x^{1/N}`, the tower maps being `Polynomial.expand`.  Contract `𝔪`
to a base level where it is nonzero, generated by `p`; `p` is irreducible over the *perfect* field
`ℚ`, hence separable, and `p.coeff 0 ≠ 0` because `x^{1/N}` is a unit, so
`DartLean.separable_expand` makes `expand ℚ d p` squarefree at every higher level — the
multiplicity of the contracted prime never grows.  That squarefreeness makes `t = levelX N₀ p`
generate `𝔪·R_𝔪`; the Krull intersection `⋂ₙ tⁿ = 0` follows from Krull dimension one
(`R_117.ratGroupAlgebra_ringKrullDim_eq_one`) via
`DartLean.krullIntersection_of_valuationRing`, and
`DartLean.isDiscreteValuationRing_of_span_maximalIdeal` concludes.

`R_117_isBezout` (`Slop/Rings/R_117/P_67.lean`) supplies the weaker half — the localizations are
valuation domains — and is what makes the Krull-intersection step available. -/

/-- `RING_000117` (`ℚ[ℚ]`) **has** `PROP_000153` (almost Dedekind domain). -/
@[dart_ring_property]
theorem P_153_R_117 : P_153 R_117 := by
  dsimp [P_153]
  refine ⟨inferInstance, inferInstance, Or.inr fun 𝔪 hm => ?_⟩
  exact R_117.isDiscreteValuationRing_atPrime 𝔪 hm

end

end DartLean
