module

public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.Rings.R_148.SigmaPrime
public import DartLean.Slop.OreExtension.SkewPolynomialDegree

@[expose] public section

namespace DartLean

namespace R_148

open DartLean.SkewPolynomial in
/-- Multiplying on the left by the monomial `Yᵏ` shifts the degree by exactly `k`, because the
twist `σ` is injective. -/
theorem natDegree_X_pow_mul (k : ℕ) {g : SkewPolynomial R_158} (hg : g ≠ 0) :
    natDegree (SkewPolynomial.monomial k (1 : R_158) * g) = k + natDegree g := by
  refine le_antisymm (natDegree_monomial_mul_le k 1 g) (le_natDegree_of_ne_zero ?_)
  rw [coeff_monomial_mul_add, one_mul]
  intro h0
  exact leadingCoeff_ne_zero hg ((phi_iterate_eq_zero_iff k _).mp h0)

open DartLean.SkewPolynomial in
theorem leadingCoeff_X_pow_mul (k : ℕ) {g : SkewPolynomial R_158} (hg : g ≠ 0) :
    leadingCoeff (SkewPolynomial.monomial k (1 : R_158) * g)
      = ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)^[k] (leadingCoeff g) := by
  rw [leadingCoeff, natDegree_X_pow_mul k hg, coeff_monomial_mul_add, one_mul, leadingCoeff]

end R_148

/-- **`PROP_000009` (prime) holds for `RING_000148`.**

Ram's ring `R = T[x; σ]` is prime because `T` is `σ`-prime.  Concretely, given `F, G ≠ 0` put
`d = deg F`, `e = deg G`.  `σ`-primeness of `T` (`R_148.sigma_prime`) supplies `n ≥ d` with
`lc(F) · σⁿ(lc G) ≠ 0`; take `r = Y^{n-d}`.  Left multiplication by the monomial `Y^k` shifts the
degree by exactly `k` and twists the leading coefficient by `σᵏ` (the twist is injective), so

  `coeff (F · Yᵏ · G) (d + k + e) = lc(F) · σ^d(σ^k(lc G)) = lc(F) · σⁿ(lc G) ≠ 0`,

whence `F · Yᵏ · G ≠ 0`.  `P_9` is symmetric, so this covers both of DART's sides. -/
@[dart_ring_property]
theorem P_9_R_148 : P_9 R_148 := by
  change ∀ F G : SkewPolynomial R_158, (∀ r : SkewPolynomial R_158, F * r * G = 0) →
    F = 0 ∨ G = 0
  intro F G hFG
  by_contra hcon
  push Not at hcon
  obtain ⟨hF, hG⟩ := hcon
  obtain ⟨n, hn, hne⟩ := R_148.sigma_prime (DartLean.SkewPolynomial.leadingCoeff F)
    (DartLean.SkewPolynomial.leadingCoeff G)
    (DartLean.SkewPolynomial.leadingCoeff_ne_zero hF)
    (DartLean.SkewPolynomial.leadingCoeff_ne_zero hG)
    (DartLean.SkewPolynomial.natDegree F)
  set d := DartLean.SkewPolynomial.natDegree F with hd
  set k := n - d with hk
  have hdk : d + k = n := by omega
  set H := SkewPolynomial.monomial k (1 : R_158) * G with hH
  have hHne : H ≠ 0 := by
    rw [hH]
    refine DartLean.SkewPolynomial.ne_zero_of_leadingCoeff_ne_zero ?_
    rw [R_148.leadingCoeff_X_pow_mul k hG]
    exact fun h0 => DartLean.SkewPolynomial.leadingCoeff_ne_zero hG
      ((R_148.phi_iterate_eq_zero_iff k _).mp h0)
  have hzero : F * H = 0 := by
    rw [hH, ← mul_assoc]
    exact hFG _
  have key := DartLean.SkewPolynomial.coeff_natDegree_add_mul F H
  rw [hzero, SkewPolynomial.coeff_zero, hH, R_148.leadingCoeff_X_pow_mul k hG,
    ← Function.iterate_add_apply, hdk] at key
  exact hne key.symm

end DartLean
