module

public import DartLean.Slop.Rings.R_73.CoeffRing
public import DartLean.Slop.RingProperties.P_16.Def

@[expose] public section

namespace DartLean

/-! # The ideal `R x²` of a skew polynomial ring is not semiprime-quotient-compatible (`PROP_000016`)

`I = R x² = {f | f₀ = f₁ = 0}` is a proper two-sided ideal, and `x R x ⊆ I` (the product
`x r x` has vanishing coefficients below `2`), but `x ∉ I`; so `R/I` is not semiprime. -/

namespace R_73

open _root_.SkewPolynomial

variable {D : Type*} [Ring D] [MulSemiringAction (Multiplicative ℕ) D]

theorem coeff_mul_eq_zero {f g : SkewPolynomial D} {a b n : ℕ}
    (hfa : ∀ i < a, f.coeff i = 0) (hgb : ∀ j < b, g.coeff j = 0) (hn : n < a + b) :
    (f * g).coeff n = 0 := by
  rw [DartLean.SkewPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rcases Nat.lt_or_ge ij.1 a with h | h
  · rw [hfa _ h, zero_mul]
  · rw [hgb ij.2 (by omega), iterate_map_zero, mul_zero]

/-- The two-sided ideal `{f | f₀ = f₁ = 0} = R x²`. -/
noncomputable def lowIdeal : TwoSidedIdeal (SkewPolynomial D) :=
  TwoSidedIdeal.mk' {f | ∀ i < 2, f.coeff i = 0}
    (fun i _ => by simp [coeff])
    (fun {f g} hf hg i hi => by simp [coeff_add, hf i hi, hg i hi])
    (fun {f} hf i hi => by simp [coeff_neg, hf i hi])
    (fun {g f} hf n hn => coeff_mul_eq_zero (a := 0) (b := 2) (fun _ h => absurd h (by omega)) hf
      (by omega))
    (fun {f g} hf n hn => coeff_mul_eq_zero (a := 2) (b := 0) hf (fun _ h => absurd h (by omega))
      (by omega))

theorem mem_lowIdeal {f : SkewPolynomial D} : f ∈ (lowIdeal (D := D)) ↔ ∀ i < 2, f.coeff i = 0 := by
  simp [lowIdeal, TwoSidedIdeal.mem_mk']

omit [MulSemiringAction (Multiplicative ℕ) D] in
theorem coeff_X_zero [Nontrivial D] : (SkewPolynomial.X : SkewPolynomial D).coeff 0 = 0 := by
  rw [← monomial_one_one_eq_X, coeff_monomial]; simp

omit [MulSemiringAction (Multiplicative ℕ) D] in
theorem coeff_X_one : (SkewPolynomial.X : SkewPolynomial D).coeff 1 = 1 := by
  rw [← monomial_one_one_eq_X, coeff_monomial]; simp

theorem X_mul_mul_X_mem [Nontrivial D] (r : SkewPolynomial D) :
    (SkewPolynomial.X * r * SkewPolynomial.X : SkewPolynomial D) ∈ (lowIdeal (D := D)) := by
  rw [mem_lowIdeal]
  intro n hn
  refine coeff_mul_eq_zero (a := 1) (b := 1) (fun i hi => ?_) (fun j hj => ?_) (by omega)
  · refine coeff_mul_eq_zero (a := 1) (b := 0) (fun i hi => ?_) (fun j hj => absurd hj (by omega))
      (by omega)
    obtain rfl : i = 0 := by omega
    exact coeff_X_zero
  · obtain rfl : j = 0 := by omega
    exact coeff_X_zero

end R_73

/-- **`RING_000073` is not fully semiprime (`PROP_000016`).**  In `B = 𝒪[Y; α]` (`bergIso`) the
elements with vanishing coefficients in degrees `0` and `1` form a proper two-sided ideal `I`
(`R_73.lowIdeal`), and `Y B Y ⊆ I` while `Y ∉ I`, so `B/I` is not semiprime. -/
@[dart_ring_property]
theorem not_P_16_R_73 (prm : R_73.Param) : ¬ P_16 (R_73 prm) := by
  intro h
  have h' : P_16 (SkewPolynomial (BergO prm)) := P_16.well_defined bergIso.symm h
  have hI : (R_73.lowIdeal (D := BergO prm)) ≠ ⊤ := by
    intro hc
    have h1 : (1 : SkewPolynomial (BergO prm)) ∈ (R_73.lowIdeal (D := BergO prm)) := by
      rw [hc]; exact TwoSidedIdeal.mem_top _
    rw [R_73.mem_lowIdeal] at h1
    have := h1 0 (by omega)
    simp at this
  have := (semiprime_quotient_iff _).mp (h' _ hI) SkewPolynomial.X
    (fun r => R_73.X_mul_mul_X_mem r)
  rw [R_73.mem_lowIdeal] at this
  have h1 := this 1 (by omega)
  rw [R_73.coeff_X_one] at h1
  exact one_ne_zero h1

end DartLean
