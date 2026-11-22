module

public import DartLean.RingProperties.P_69.Def
public import DartLean.Slop.Rings.R_73.Def

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000073` is **not** a right Ore domain (`PROP_000069`)

DART records `PROP_000069` for Bergman's ring `B = {a ∈ ℚ(X)[Y; α] : ν_n(a) ≥ 0 for all odd n}`
as `has_on_right = false` (with `has_on_left` left *unknown* — `null` — in the database), reason:

> `$YR ∩ xYR = \{0\}$` one has even degrees of x, one has odd degrees

`P_69` is `IsDomain R ∧ Nonempty (OreLocalization.OreSet R⁰)`, and Mathlib's `OreSet` is the
**left** Ore condition (`∀ r s, ∃ r' s', s' * r = r' * s`), matching this project's left-handed
convention.  So `P_69.right R = P_69.left Rᵐᵒᵖ` is exactly "`R` is a *right* Ore domain":
`∀ r ∈ R, s ∈ R⁰, ∃ r' s', r * s' = s * r'`.  Refuting it is refuting the right Ore condition.

## The computation

Take `r = xY` and `s = Y` (`x` = the variable of `ℚ(X)`, viewed as a constant of `A`; `Y` = the
skew variable).  For `b = Σ dᵢ Yⁱ ∈ B`,

* `Y · b = Σ α(dᵢ) Y^{i+1}`, whose coefficients lie in `α(ℚ(X)) = ℚ(X²)`;
* `xY · b = Σ x·α(dᵢ) Y^{i+1}`, whose coefficients lie in `x·ℚ(X²)`.

`ℚ(X) = ℚ(X²) ⊕ x·ℚ(X²)`, so `YB ∩ xYB = 0` — DART's "one has even degrees of x, one has odd
degrees".  Formalized here as `X_notMem_range_alphaRat`: `x ∉ α(ℚ(X))`, because
`p(X²) = X·q(X²)` compares an *even* natural degree `2 deg p` with an *odd* one `1 + 2 deg q`.
That is all the "parity" that is needed; no valuation or field-degree theory. -/

/-! ### `x ∉ ℚ(X²) = range α` -/

/-- **The variable `x` is not of the form `α(r) = r(X²)`.**  Writing `r = p/q`, `α(r) = x` says
`p(X²) = X·q(X²)`, i.e. `2·deg p = 1 + 2·deg q`: even `=` odd. -/
theorem X_notMem_range_alphaRat (r : RatFunc ℚ) :
    alphaRat r ≠ algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X := by
  induction r using RatFunc.induction_on with
  | _ p q hq =>
    intro h
    have hEq : Polynomial.expand ℚ 2 q ≠ 0 := fun h0 =>
      hq ((Polynomial.expand_eq_zero (by norm_num)).mp h0)
    have hEq' : algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.expand ℚ 2 q) ≠ 0 := fun h0 =>
      hEq (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by rw [h0, map_zero]))
    rw [map_div₀, alphaRat_algebraMap, alphaRat_algebraMap, div_eq_iff hEq'] at h
    have hpoly : Polynomial.expand ℚ 2 p = Polynomial.X * Polynomial.expand ℚ 2 q := by
      refine IsFractionRing.injective ℚ[X] (RatFunc ℚ) ?_
      rw [map_mul]
      exact h
    have hd := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hEq, Polynomial.natDegree_X,
      Polynomial.natDegree_expand, Polynomial.natDegree_expand] at hd
    omega

/-- **`α(d) = x·α(e)` forces `d = e = 0`**: otherwise `α(d/e) = x`, contradicting
`X_notMem_range_alphaRat`.  This is `ℚ(X²) ∩ x·ℚ(X²) = 0`. -/
theorem eq_zero_of_alphaRat_eq_X_mul {d e : RatFunc ℚ}
    (h : alphaRat d = algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X * alphaRat e) :
    d = 0 ∧ e = 0 := by
  by_cases he : e = 0
  · subst he
    rw [map_zero, mul_zero] at h
    exact ⟨alphaRat_injective (by rw [h, map_zero]), rfl⟩
  · exfalso
    have hae : alphaRat e ≠ 0 := fun h0 => he (alphaRat_injective (by rw [h0, map_zero]))
    refine X_notMem_range_alphaRat (d / e) ?_
    rw [map_div₀, h, mul_div_assoc, div_self hae, mul_one]

/-! ### The coefficients of `(c·Y) · f` -/

namespace SkewPolynomial

/-- `(monomial 1 c · f)` has `(n+1)`-st coefficient `c · φ(coeff f n)`: the twisted analogue of
`coeff (c X f) (n+1) = c · coeff f n`. -/
theorem coeff_monomial_one_mul {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]
    (c : R) (f : SkewPolynomial R) (n : ℕ) :
    (SkewPolynomial.monomial 1 c * f).coeff (n + 1)
      = c * (SkewPolynomial.φ : R →+* R) (f.coeff n) := by
  rw [DartLean.SkewPolynomial.coeff_mul, Finset.sum_eq_single (1, n)]
  · simp [SkewPolynomial.coeff_monomial]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hi : i ≠ 1 := by
      rintro rfl
      have hj : j = n := by omega
      exact hne (by rw [hj])
    simp [SkewPolynomial.coeff_monomial, Ne.symm hi]
  · intro hmem
    exact absurd ((Finset.mem_antidiagonal (a := (1, n))).mpr (by omega)) hmem

end SkewPolynomial

/-! ### `Y` and `xY` as elements of `B`, and `YB ∩ xYB = 0` -/

variable (prm : R_73.Param)

/-- The skew variable `Y`, as an element of `B`. -/
noncomputable def R_73Y : R_73 prm := ⟨SkewPolynomial.X, Y_mem_R_73Sub⟩

theorem monomial_one_ratX_mem_R_73Sub :
    (SkewPolynomial.monomial 1 (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X) : BergmanA)
      ∈ R_73Sub prm := by
  intro i
  rw [SkewPolynomial.coeff_monomial]
  split_ifs
  · exact polynomial_mem_bergmanO _
  · exact (bergmanO prm).zero_mem

/-- `xY`, as an element of `B`. -/
noncomputable def R_73XY : R_73 prm :=
  ⟨SkewPolynomial.monomial 1 (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X),
    monomial_one_ratX_mem_R_73Sub prm⟩

theorem R_73Y_ne_zero : R_73Y prm ≠ 0 := by
  intro h
  have hv : (SkewPolynomial.X : BergmanA) = 0 := congrArg Subtype.val h
  rw [← SkewPolynomial.monomial_one_one_eq_X] at hv
  simp at hv

variable {prm} in
/-- **`Y·B ∩ xY·B = 0`** — DART's reason for `PROP_000069` on the right.  Coefficientwise,
`α(bₙ) = x·α(aₙ)`, which forces `aₙ = bₙ = 0` by `eq_zero_of_alphaRat_eq_X_mul`. -/
theorem R_73_Y_inter_XY {a b : R_73 prm} (h : R_73Y prm * b = R_73XY prm * a) :
    a = 0 ∧ b = 0 := by
  have hval : (SkewPolynomial.X : BergmanA) * b.val
      = SkewPolynomial.monomial 1 (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X) * a.val :=
    congrArg Subtype.val h
  have hcoeff : ∀ n : ℕ, alphaRat (b.val.coeff n)
      = algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X * alphaRat (a.val.coeff n) := by
    intro n
    have hn := congrArg (fun f : BergmanA => f.coeff (n + 1)) hval
    simp only [← SkewPolynomial.monomial_one_one_eq_X] at hn
    rw [SkewPolynomial.coeff_monomial_one_mul, SkewPolynomial.coeff_monomial_one_mul] at hn
    simpa [phi_eq_alphaRat] using hn
  have ha : a.val = 0 := SkewPolynomial.ext fun n => by
    rw [SkewPolynomial.coeff_zero]
    exact (eq_zero_of_alphaRat_eq_X_mul (hcoeff n)).2
  have hb : b.val = 0 := SkewPolynomial.ext fun n => by
    rw [SkewPolynomial.coeff_zero]
    exact (eq_zero_of_alphaRat_eq_X_mul (hcoeff n)).1
  exact ⟨Subtype.ext ha, Subtype.ext hb⟩

/-! ### The right Ore condition fails -/

/-- **`B` does not satisfy the right Ore condition.**  With `r = xY` and the non-zero-divisor
`s = Y`, a right Ore pair would give `Y·b = xY·a` with `a ≠ 0`, contradicting
`R_73_Y_inter_XY`. -/
theorem R_73_not_right_ore :
    ¬ Nonempty (OreLocalization.OreSet (nonZeroDivisors (R_73 prm)ᵐᵒᵖ)) := by
  intro h
  have key := OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mp h
  have hyne : (MulOpposite.op (R_73Y prm) : (R_73 prm)ᵐᵒᵖ) ≠ 0 := by
    simpa using R_73Y_ne_zero prm
  have hy : (MulOpposite.op (R_73Y prm) : (R_73 prm)ᵐᵒᵖ) ∈ nonZeroDivisors (R_73 prm)ᵐᵒᵖ :=
    mem_nonZeroDivisors_of_ne_zero hyne
  obtain ⟨r', s', hrs⟩ := key (MulOpposite.op (R_73XY prm)) ⟨MulOpposite.op (R_73Y prm), hy⟩
  have h1 : R_73XY prm * (s' : (R_73 prm)ᵐᵒᵖ).unop = R_73Y prm * r'.unop := by
    simpa using congrArg MulOpposite.unop hrs
  have hs0 : (s' : (R_73 prm)ᵐᵒᵖ).unop ≠ 0 := by
    have := nonZeroDivisors.coe_ne_zero s'
    simp only [ne_eq, MulOpposite.unop_eq_zero_iff]
    exact this
  exact hs0 (R_73_Y_inter_XY h1.symm).1

/-- `PROP_000069` on the right (`has_on_right = false`): `RING_000073` is **not** a right Ore
domain.  (DART leaves the left-hand cell `null`; nothing is claimed about it here.) -/
@[dart_ring_property]
theorem not_P_69_right_R_73 : ¬ P_69.right (R_73 prm) := by
  rintro ⟨-, h⟩
  exact R_73_not_right_ore prm h

end DartLean
