module

public import DartLean.Slop.Rings.R_73.Def

@[expose] public section

namespace DartLean

open _root_.Polynomial Multiplicative

/-! # Clearing denominators and reducing coefficients in Bergman's `A = ℚ(X)[Y; α]`

Infrastructure for Bergman's Proposition 2 (`Rings/R_73/P_74.lean`).  Three themes:

1. **The polynomial-coefficient subring.**  `polyToA : ℚ[X][Y; α] ↪ A` is `SkewPolynomial`
   functoriality applied to `ℚ[X] ↪ ℚ(X)`; its image is contained in `B`.  Composing with the
   reduction `redY m : ℚ[X][Y; α] → k_m[Y; ᾱ]` of `CyclotomicResidue.lean` gives the reduction map
   Bergman's proof needs, defined on honest polynomial coefficients only.

2. **Clearing denominators.**  `exists_polyClear`: multiplying `a ∈ A` on the left by the constant
   `denomProd a = ∏ⱼ denom(aⱼ)` lands in the image of `polyToA`.  For `a ∈ B` the multiplier is
   *prime to every `Φ_n`, `n ∈ S`* (`not_dvd_denomProd`), because membership in `𝒪` forces `Φ_n ∤ denom aⱼ`
   (`not_dvd_denom_of_mem_bergmanO`) — this is what keeps the reduction of `a` nonzero.
   `exists_clear` is the two-sided variant: for any `b ∈ A` and any nonzero constant `x` there is a
   nonzero constant `x'` with `x'·b = γ·x` and `γ` of polynomial coefficients.  It is what moves a
   constant from the left of a product to the right of it.

3. **`B·d = d·B` for a nonzero constant `d`** (`exists_mul_C_comm`), Bergman's "all valuations of
   `b` and `d⁻¹bd` are the same".  This is where the *multiplicity* form of his footnote is used:
   `x/α^j(x) ∈ 𝒪` needs `ν_n(α^j x) = ν_n(x)`, not just `≥`.
-/

variable {prm : R_73.Param}

/-- `ℚ[X] ↪ ℚ(X)`. -/
noncomputable abbrev qToRat : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)

theorem qToRat_ne_zero {u : ℚ[X]} (hu : u ≠ 0) : qToRat u ≠ 0 := fun h =>
  hu ((IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (by rw [h, map_zero]))

theorem qToRat_injective : Function.Injective qToRat := IsFractionRing.injective ℚ[X] (RatFunc ℚ)

/-- `x·denom x = num x` in `ℚ(X)`. -/
theorem ratFunc_mul_denom_eq_num (x : RatFunc ℚ) : x * qToRat x.denom = qToRat x.num := by
  have hd : qToRat x.denom ≠ 0 := qToRat_ne_zero x.denom_ne_zero
  have h := RatFunc.num_div_denom x
  have h2 := congrArg (fun y => y * qToRat x.denom) h
  simp only [div_mul_cancel₀ _ hd] at h2
  exact h2.symm

/-! ### `α` on polynomials and on rational functions -/

theorem alphaRat_iterate_algebraMap (j : ℕ) (q : ℚ[X]) :
    (⇑alphaRat)^[j] (qToRat q) = qToRat ((⇑expandTwo)^[j] q) := by
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
      have h1 : alphaRat (qToRat q) = qToRat (expandTwo q) := by
        rw [expandTwo_apply, alphaRat_algebraMap]
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, ih]

theorem expandTwo_iterate_ne_zero (j : ℕ) {q : ℚ[X]} (hq : q ≠ 0) :
    (⇑expandTwo)^[j] q ≠ 0 := fun h =>
  hq ((expandTwo_injective.iterate j) (by rw [h, iterate_map_zero]))

/-! ### `ℚ[X][Y; α] ↪ A` -/

/-- The inclusion of the skew polynomials with *polynomial* coefficients into `A`. -/
noncomputable def polyToA : SkewPolynomial ℚ[X] →+* BergmanA :=
  SkewPolynomial.mapRingHom qToRat (fun q => by
    rw [phi_poly, phi_eq_alphaRat, expandTwo_apply, alphaRat_algebraMap])

@[simp] theorem coeff_polyToA (p : SkewPolynomial ℚ[X]) (j : ℕ) :
    SkewPolynomial.coeff (polyToA p) j = qToRat (SkewPolynomial.coeff p j) :=
  SkewPolynomial.coeff_mapRingHom _ _ _ _

theorem polyToA_injective : Function.Injective polyToA :=
  SkewPolynomial.mapRingHom_injective _ _ qToRat_injective

theorem polyToA_monomial (n : ℕ) (q : ℚ[X]) :
    polyToA (SkewPolynomial.monomial n q) = SkewPolynomial.monomial n (qToRat q) :=
  SkewPolynomial.mapRingHom_monomial _ _ n q

theorem polyToA_C (q : ℚ[X]) :
    polyToA (SkewPolynomial.C q) = SkewPolynomial.C (qToRat q) :=
  SkewPolynomial.mapRingHom_monomial _ _ 0 q

theorem polyToA_mem_R_73Sub (p : SkewPolynomial ℚ[X]) : polyToA p ∈ R_73Sub prm := by
  intro j
  rw [coeff_polyToA]
  exact polynomial_mem_bergmanO _

theorem C_qToRat_mul_C_qToRat (u v : ℚ[X]) :
    (SkewPolynomial.C (qToRat u) : BergmanA) * SkewPolynomial.C (qToRat v)
      = SkewPolynomial.C (qToRat (u * v)) := by
  rw [← SkewPolynomial.C_mul, ← map_mul]

/-- The coefficients of `C c * a` are those of `a` scaled by `c` (no twist: `c` is a constant on
the left). -/
theorem coeff_C_mul (c : RatFunc ℚ) (a : BergmanA) (j : ℕ) :
    SkewPolynomial.coeff (SkewPolynomial.C c * a) j = c * SkewPolynomial.coeff a j := by
  rw [← SkewPolynomial.monomial_zero_left, SkewPolynomial.coeff_monomial_mul,
    ite_eq_left (Nat.zero_le _), Function.iterate_zero_apply, Nat.sub_zero]

/-! ### Denominators of elements of `𝒪` -/

/-- Membership in Bergman's `𝒪` is visible on the *reduced* denominator: no `Φ_n` divides it. -/
theorem not_dvd_denom_of_mem_bergmanO {r : RatFunc ℚ} (hr : r ∈ bergmanO prm) {n : ℕ}
    (hn : n ∈ prm.S) : ¬ cyclotomic n ℚ ∣ r.denom := by
  obtain ⟨p, q, hq, hrq⟩ := hr n hn
  intro hdvd
  have hkey : r.num * q = p * r.denom := by
    refine qToRat_injective ?_
    rw [map_mul, map_mul]
    linear_combination (-(qToRat q)) * ratFunc_mul_denom_eq_num r + (qToRat r.denom) * hrq
  have hdq : r.denom ∣ q :=
    (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_right
      ⟨p, by rw [mul_comm q, hkey, mul_comm]⟩
  exact hq (hdvd.trans hdq)

/-! ### Clearing denominators -/

/-- The product of the denominators of the coefficients of `a`. -/
noncomputable def denomProd (a : BergmanA) : ℚ[X] :=
  ∏ j ∈ SkewPolynomial.support a, (SkewPolynomial.coeff a j).denom

theorem denomProd_ne_zero (a : BergmanA) : denomProd a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => (SkewPolynomial.coeff a j).denom_ne_zero

theorem denom_dvd_denomProd {a : BergmanA} {j : ℕ} (hj : j ∈ SkewPolynomial.support a) :
    (SkewPolynomial.coeff a j).denom ∣ denomProd a :=
  Finset.dvd_prod_of_mem _ hj

/-- For `a ∈ B` the denominator-clearing constant is prime to every `Φ_n`, `n ∈ S`. -/
theorem not_dvd_denomProd {a : BergmanA} (ha : a ∈ R_73Sub prm) {n : ℕ} (hn : n ∈ prm.S) :
    ¬ cyclotomic n ℚ ∣ denomProd a := by
  rw [denomProd, Prime.dvd_finsetProd_iff (cyclotomic_prime_rat (prm.pos hn))]
  rintro ⟨j, _, hj⟩
  exact not_dvd_denom_of_mem_bergmanO (ha j) hn hj

/-- Multiplying on the left by `denomProd a` clears all denominators. -/
theorem exists_polyClear (a : BergmanA) :
    ∃ p : SkewPolynomial ℚ[X], polyToA p = SkewPolynomial.C (qToRat (denomProd a)) * a := by
  refine SkewPolynomial.exists_mapRingHom_eq _ _ fun j => ?_
  rw [coeff_C_mul]
  by_cases hj : j ∈ SkewPolynomial.support a
  · obtain ⟨s, hs⟩ := denom_dvd_denomProd hj
    refine ⟨s * (SkewPolynomial.coeff a j).num, ?_⟩
    rw [map_mul, hs, map_mul]
    linear_combination (-(qToRat s)) * ratFunc_mul_denom_eq_num (SkewPolynomial.coeff a j)
  · exact ⟨0, by rw [map_zero, SkewPolynomial.notMem_support_iff.mp hj, mul_zero]⟩

/-- **Moving a constant across an element of `A`.**  Given `b ∈ A` and a nonzero polynomial `x`,
there are a nonzero polynomial `x'` and a `γ` with polynomial coefficients such that
`x'·b = γ·x`.  (Both are built monomial by monomial: for `b = d·Yⁿ` one takes
`x' = αⁿ(x)·denom d` and `γ = num d · Yⁿ`.) -/
theorem exists_clear (x : ℚ[X]) (hx : x ≠ 0) (b : BergmanA) :
    ∃ (x' : ℚ[X]) (γ : SkewPolynomial ℚ[X]), x' ≠ 0 ∧
      SkewPolynomial.C (qToRat x') * b = polyToA γ * SkewPolynomial.C (qToRat x) := by
  induction b using SkewPolynomial.induction with
  | h0 => exact ⟨1, 0, one_ne_zero, by simp⟩
  | ha n d q _ _ ih =>
      obtain ⟨x₂, γ₂, hx₂, hq⟩ := ih
      obtain ⟨x₁, hx₁def⟩ : ∃ x₁ : ℚ[X], x₁ = (⇑expandTwo)^[n] x * d.denom := ⟨_, rfl⟩
      have hx₁ : x₁ ≠ 0 := by
        rw [hx₁def]
        exact mul_ne_zero (expandTwo_iterate_ne_zero n hx) d.denom_ne_zero
      have hcoef : qToRat x₁ * d = qToRat d.num * qToRat ((⇑expandTwo)^[n] x) := by
        rw [hx₁def, map_mul, mul_assoc, mul_comm (qToRat d.denom) d, ratFunc_mul_denom_eq_num,
          mul_comm]
      have hmon : SkewPolynomial.C (qToRat x₁) * SkewPolynomial.monomial n d
          = polyToA (SkewPolynomial.monomial n d.num) * SkewPolynomial.C (qToRat x) := by
        rw [SkewPolynomial.C_mul_monomial, polyToA_monomial, SkewPolynomial.monomial_mul_C,
          phi_eq_alphaRat, alphaRat_iterate_algebraMap, hcoef]
      refine ⟨x₁ * x₂, SkewPolynomial.C x₂ * SkewPolynomial.monomial n d.num
        + SkewPolynomial.C x₁ * γ₂, mul_ne_zero hx₁ hx₂, ?_⟩
      have hstep : SkewPolynomial.C (qToRat (x₁ * x₂)) * (SkewPolynomial.monomial n d + q)
          = SkewPolynomial.C (qToRat x₂) *
              (SkewPolynomial.C (qToRat x₁) * SkewPolynomial.monomial n d)
            + SkewPolynomial.C (qToRat x₁) * (SkewPolynomial.C (qToRat x₂) * q) := by
        rw [mul_add]
        congr 1
        · rw [← mul_assoc, C_qToRat_mul_C_qToRat, mul_comm x₂ x₁]
        · rw [← mul_assoc, C_qToRat_mul_C_qToRat]
      have hRHS : polyToA (SkewPolynomial.C x₂ * SkewPolynomial.monomial n d.num
            + SkewPolynomial.C x₁ * γ₂) * SkewPolynomial.C (qToRat x)
          = SkewPolynomial.C (qToRat x₂) *
              (polyToA (SkewPolynomial.monomial n d.num) * SkewPolynomial.C (qToRat x))
            + SkewPolynomial.C (qToRat x₁) * (polyToA γ₂ * SkewPolynomial.C (qToRat x)) := by
        rw [map_add, map_mul, map_mul, polyToA_C, polyToA_C, add_mul, mul_assoc, mul_assoc]
      rw [hstep, hmon, hq, hRHS]

/-! ### `B·d = d·B` for a nonzero constant `d` -/

/-- **The multiplicity form of Bergman's footnote, in the form his Case 2 consumes**: for a
nonzero polynomial `x`, the ratio `x/αʲ(x)` is a unit of `𝒪` — every `Φ_n` divides `x` and
`αʲ(x) = x(X^{2ʲ})` to the same order. -/
theorem alphaRatio_mem_bergmanO {x : ℚ[X]} (hx : x ≠ 0) (j : ℕ) :
    qToRat x * (qToRat ((⇑expandTwo)^[j] x))⁻¹ ∈ bergmanO prm := by
  intro n hnS
  obtain ⟨m, hm⟩ := oddCyc_of_odd (prm.odd n hnS) (prm.pos hnS)
  rw [← hm]
  obtain ⟨t, y, hxy, hny⟩ := exists_pow_mul_not_dvd (oddCyc_prime m) x hx
  obtain ⟨z, hz, hnz⟩ := expandTwo_iterate_pow_mul m j t hny
  have hPne : qToRat (oddCyc m ^ t) ≠ 0 := qToRat_ne_zero (pow_ne_zero t (oddCyc_ne_zero m))
  have hZne : qToRat z ≠ 0 := qToRat_ne_zero (fun h => hnz (h ▸ dvd_zero _))
  refine ⟨y, z, hnz, ?_⟩
  rw [hxy, hz, map_mul, map_mul]
  field_simp

/-- The commutation rule for a nonzero constant, coefficientwise. -/
theorem exists_mul_C_comm_aux {c : RatFunc ℚ} (hc : c ≠ 0) (b : BergmanA) :
    ∃ b' : BergmanA, SkewPolynomial.C c * b = b' * SkewPolynomial.C c ∧
      ∀ i, SkewPolynomial.coeff b' i
        = SkewPolynomial.coeff b i * c * ((⇑alphaRat)^[i] c)⁻¹ := by
  induction b using SkewPolynomial.induction with
  | h0 => exact ⟨0, by simp, by simp⟩
  | ha n d q _ _ ih =>
      obtain ⟨b', hb', hcoeff⟩ := ih
      have hne : (⇑alphaRat)^[n] c ≠ 0 := fun h =>
        hc (alphaRat_injective.iterate n (by rw [h, iterate_map_zero]))
      have hv : c * d = d * c * ((⇑alphaRat)^[n] c)⁻¹ * ((⇑alphaRat)^[n] c) := by
        field_simp
      refine ⟨SkewPolynomial.monomial n (d * c * ((⇑alphaRat)^[n] c)⁻¹) + b', ?_, ?_⟩
      · rw [mul_add, SkewPolynomial.C_mul_monomial, hb', add_mul, SkewPolynomial.monomial_mul_C,
          phi_eq_alphaRat, ← hv]
      · intro i
        rw [SkewPolynomial.coeff_add, SkewPolynomial.coeff_add, hcoeff,
          SkewPolynomial.coeff_monomial, SkewPolynomial.coeff_monomial]
        split_ifs with hni
        · subst hni
          ring
        · ring

/-- **`d·B ⊆ B·d` for a nonzero polynomial constant `d`** (Bergman's `Bd = dB`).  This is exactly
what makes a nonzero polynomial of `I` generate a nonzero two-sided ideal inside `I`. -/
theorem exists_mul_C_comm {x : ℚ[X]} (hx : x ≠ 0) {b : BergmanA} (hb : b ∈ R_73Sub prm) :
    ∃ b' ∈ R_73Sub prm, SkewPolynomial.C (qToRat x) * b = b' * SkewPolynomial.C (qToRat x) := by
  obtain ⟨b', hmul, hcoeff⟩ := exists_mul_C_comm_aux (qToRat_ne_zero hx) b
  refine ⟨b', fun i => ?_, hmul⟩
  rw [hcoeff, mul_assoc]
  refine (bergmanO prm).mul_mem (hb i) ?_
  rw [alphaRat_iterate_algebraMap]
  exact alphaRatio_mem_bergmanO hx i

end DartLean
