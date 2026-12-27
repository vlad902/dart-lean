module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

@[expose] public section

namespace DartLean

open Polynomial

/-! # Cyclotomic polynomials under the substitution `X ↦ X²`

**Bergman's footnote 1** (G. M. Bergman, *A ring primitive on the right but not on the left*,
Proc. Amer. Math. Soc. **15** (1964) 473–475, p. 474): for odd `n`, the `Φ_n`-adic valuation of
`r(X)` and of `r(X²)` agree, *because squaring permutes the primitive `n`-th roots of unity when
`n` is odd*.  This is the fact that makes Bergman's ring `B ⊆ ℚ(X)[Y; α]` closed under
multiplication, and DART's `RING_000073` depends on it.

Only the divisibility form is needed downstream, and it has an elementary proof that avoids
roots of unity entirely:

* `Φ_n(X) ∣ Φ_n(X²)` for odd `n`, which is Mathlib's
  `Polynomial.cyclotomic_expand_eq_cyclotomic_mul` with `p = 2` (`Φ_n(X²) = Φ_{2n}(X)·Φ_n(X)`);
* hence `X ↦ X²` descends to a ring endomorphism `τ` of `K = ℚ[X]/(Φ_n)`;
* `K` is a **field** (`Φ_n` is irreducible over `ℚ`), so `τ` is injective;
* therefore `Φ_n ∣ q(X²) ↔ Φ_n ∣ q(X)`.

(The "permutation of roots" formulation is the same statement: `τ` is the field automorphism
`ζ ↦ ζ²` of `ℚ(ζ_n)`, whose bijectivity is what injectivity of `τ` encodes.)

`Polynomial.expand ℚ 2 q` is Mathlib's `q(X²)`.
-/

/-- Odd naturals are not divisible by `2`. -/
private theorem not_two_dvd_of_odd {n : ℕ} (hn : Odd n) : ¬ (2 ∣ n) := by
  obtain ⟨k, rfl⟩ := hn
  omega

/-- `Φ_n(X) ∣ Φ_n(X²)` for `n` odd: indeed `Φ_n(X²) = Φ_{2n}(X)·Φ_n(X)`. -/
theorem cyclotomic_dvd_expand_two_cyclotomic {n : ℕ} (hn : Odd n) :
    cyclotomic n ℚ ∣ expand ℚ 2 (cyclotomic n ℚ) := by
  rw [cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two (not_two_dvd_of_odd hn) ℚ]
  exact dvd_mul_left _ _

/-- The easy direction: `Φ_n ∣ q` implies `Φ_n ∣ q(X²)`, for `n` odd. -/
theorem dvd_expand_two_of_dvd {n : ℕ} (hn : Odd n) {q : ℚ[X]} (h : cyclotomic n ℚ ∣ q) :
    cyclotomic n ℚ ∣ expand ℚ 2 q := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul]
  exact Dvd.dvd.mul_right (cyclotomic_dvd_expand_two_cyclotomic hn) _

/-- **Bergman's footnote, divisibility form.**  For `n` odd and positive and `q ∈ ℚ[X]`,
`Φ_n(X) ∣ q(X²)` if and only if `Φ_n(X) ∣ q(X)`. -/
theorem cyclotomic_dvd_expand_two_iff {n : ℕ} (hn : Odd n) (hpos : 0 < n) (q : ℚ[X]) :
    cyclotomic n ℚ ∣ expand ℚ 2 q ↔ cyclotomic n ℚ ∣ q := by
  refine ⟨?_, dvd_expand_two_of_dvd hn⟩
  intro h
  have hmax : (Ideal.span {cyclotomic n ℚ}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (cyclotomic.irreducible_rat hpos)
  let _fld : Field (ℚ[X] ⧸ Ideal.span {cyclotomic n ℚ}) := Ideal.Quotient.field _
  -- `τ : K → K` induced by `X ↦ X²`
  let τ : (ℚ[X] ⧸ Ideal.span {cyclotomic n ℚ}) →+* (ℚ[X] ⧸ Ideal.span {cyclotomic n ℚ}) :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk (Ideal.span {cyclotomic n ℚ})).comp (expand ℚ 2))
      (by
        intro a ha
        simp only [RingHom.coe_comp, Function.comp_apply]
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact dvd_expand_two_of_dvd hn (Ideal.mem_span_singleton.mp ha))
  have hτ : τ (Ideal.Quotient.mk _ q) = 0 := by
    change (Ideal.Quotient.mk (Ideal.span {cyclotomic n ℚ})) (expand ℚ 2 q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact h
  -- `τ` is injective because its source is a field
  have hq : (Ideal.Quotient.mk (Ideal.span {cyclotomic n ℚ})) q = 0 := by
    by_contra hx0
    have hu : IsUnit (τ (Ideal.Quotient.mk (Ideal.span {cyclotomic n ℚ}) q)) :=
      (isUnit_iff_ne_zero.mpr hx0).map τ
    rw [hτ] at hu
    exact not_isUnit_zero hu
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  exact hq

/-- Contrapositive form, the one used to see that Bergman's coefficient ring is stable under
`α : r(X) ↦ r(X²)`. -/
theorem not_cyclotomic_dvd_expand_two {n : ℕ} (hn : Odd n) (hpos : 0 < n) {q : ℚ[X]}
    (h : ¬ cyclotomic n ℚ ∣ q) : ¬ cyclotomic n ℚ ∣ expand ℚ 2 q :=
  fun hd => h ((cyclotomic_dvd_expand_two_iff hn hpos q).mp hd)

/-! ## The multiplicity form

Bergman's Proposition 2 needs more than the divisibility form: it needs `ν_n(r(X²)) = ν_n(r(X))`
as an equality of *multiplicities*.  (The divisibility form only gives
`ν_n(r(X²)) ≥ ν_n(r(X))`.)  The extra ingredient is that `Φ_n` and `Φ_{2n}` are non-associate:

* if `Φ_n ∣ Φ_{2n}` then, both being monic irreducible, `Φ_n = Φ_{2n}`;
* `expand₂ Φ_n = Φ_{2n}·Φ_n` (`n` odd) and `expand₂ Φ_{2n} = Φ_{4n}` (`2 ∣ 2n`), so the assumed
  equality would give `Φ_{4n} = Φ_n·Φ_n` — impossible, `Φ_{4n}` being irreducible and `Φ_n` not a
  unit.

Then `q = Φ_nᵗ·q'` with `Φ_n ∤ q'` gives `q(X²) = Φ_nᵗ·(Φ_{2n}ᵗ·q'(X²))` with `Φ_n` dividing
neither factor of the second parenthesis, so the exponent is again exactly `t`. -/

theorem not_isUnit_cyclotomic_rat {n : ℕ} (hpos : 0 < n) : ¬ IsUnit (cyclotomic n ℚ) :=
  (cyclotomic.irreducible_rat hpos).not_isUnit

/-- `Φ_n` and `Φ_{2n}` are non-associate, for `n` odd and positive. -/
theorem not_cyclotomic_dvd_cyclotomic_mul_two {n : ℕ} (hn : Odd n) (hpos : 0 < n) :
    ¬ cyclotomic n ℚ ∣ cyclotomic (n * 2) ℚ := by
  intro hdvd
  have heq : cyclotomic n ℚ = cyclotomic (n * 2) ℚ :=
    Polynomial.eq_of_monic_of_associated (cyclotomic.monic n ℚ) (cyclotomic.monic (n * 2) ℚ)
      ((cyclotomic.irreducible_rat hpos).associated_of_dvd
        (cyclotomic.irreducible_rat (n := n * 2) (by omega)) hdvd)
  have h1 : expand ℚ 2 (cyclotomic n ℚ) = cyclotomic (n * 2) ℚ * cyclotomic n ℚ :=
    cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two (not_two_dvd_of_odd hn) ℚ
  have h2 : expand ℚ 2 (cyclotomic (n * 2) ℚ) = cyclotomic (n * 2 * 2) ℚ :=
    expand_cyclotomic_of_dvd (m := 2) (n := n * 2) ⟨n, by ring⟩ ℚ
  have hsq : cyclotomic (n * 2 * 2) ℚ = cyclotomic n ℚ * cyclotomic n ℚ := by
    rw [← h2, ← heq, h1, ← heq]
  rcases (cyclotomic.irreducible_rat (n := n * 2 * 2) (by omega)).isUnit_or_isUnit hsq with h | h <;>
    exact not_isUnit_cyclotomic_rat hpos h

/-- Extraction of the exact power of a prime dividing a nonzero polynomial, by induction on the
degree (no `multiplicity` API needed). -/
theorem exists_pow_mul_not_dvd {P : ℚ[X]} (hP : Prime P) (x : ℚ[X]) (hx : x ≠ 0) :
    ∃ (t : ℕ) (y : ℚ[X]), x = P ^ t * y ∧ ¬ P ∣ y := by
  have hPdeg : 0 < P.natDegree := by
    rcases Nat.eq_zero_or_pos P.natDegree with h | h
    · obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp h
      refine absurd ?_ hP.not_isUnit
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hP.ne_zero (by rw [← ha, map_zero])
      rw [← ha]
      exact (Polynomial.isUnit_C).mpr (isUnit_iff_ne_zero.mpr ha0)
    · exact h
  suffices H : ∀ (n : ℕ) (x : ℚ[X]), x.natDegree ≤ n → x ≠ 0 →
      ∃ (t : ℕ) (y : ℚ[X]), x = P ^ t * y ∧ ¬ P ∣ y from H x.natDegree x le_rfl hx
  intro n
  induction n with
  | zero =>
    intro x hdeg hx0
    refine ⟨0, x, by rw [pow_zero, one_mul], fun hd => ?_⟩
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hdeg)
    have ha0 : a ≠ 0 := fun h => hx0 (by rw [← ha, h, map_zero])
    exact hP.not_isUnit (isUnit_of_dvd_unit hd
      (by rw [← ha]; exact (Polynomial.isUnit_C).mpr (isUnit_iff_ne_zero.mpr ha0)))
  | succ n ih =>
    intro x hdeg hx0
    by_cases hd : P ∣ x
    · obtain ⟨y, rfl⟩ := hd
      have hy0 : y ≠ 0 := fun h => hx0 (by rw [h, mul_zero])
      have hydeg : y.natDegree ≤ n := by
        have := Polynomial.natDegree_mul hP.ne_zero hy0
        omega
      obtain ⟨t, z, hz, hnd⟩ := ih y hydeg hy0
      exact ⟨t + 1, z, by rw [hz, pow_succ']; ring, hnd⟩
    · exact ⟨0, x, by rw [pow_zero, one_mul], hd⟩

/-- **The multiplicity form of Bergman's footnote**, in the shape it is used: substituting
`X ↦ X²` neither creates nor destroys factors of `Φ_n` (`n` odd). -/
theorem expand_two_pow_mul {n : ℕ} (hn : Odd n) (hpos : 0 < n) (t : ℕ) {y : ℚ[X]}
    (hy : ¬ cyclotomic n ℚ ∣ y) :
    ∃ z : ℚ[X], expand ℚ 2 (cyclotomic n ℚ ^ t * y) = cyclotomic n ℚ ^ t * z ∧
      ¬ cyclotomic n ℚ ∣ z := by
  have hprime : Prime (cyclotomic n ℚ) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (cyclotomic.irreducible_rat hpos)
  refine ⟨cyclotomic (n * 2) ℚ ^ t * expand ℚ 2 y, ?_, ?_⟩
  · rw [map_mul, map_pow, cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two
      (not_two_dvd_of_odd hn) ℚ, mul_pow]
    ring
  · intro h
    rcases hprime.dvd_mul.mp h with h | h
    · exact not_cyclotomic_dvd_cyclotomic_mul_two hn hpos (hprime.dvd_of_dvd_pow h)
    · exact not_cyclotomic_dvd_expand_two hn hpos hy h

/-- The iterated form: `x ↦ x(X^{2ʲ})` also preserves the exact power of `Φ_n`. -/
theorem expand_two_iterate_pow_mul {n : ℕ} (hn : Odd n) (hpos : 0 < n) (j t : ℕ) {y : ℚ[X]}
    (hy : ¬ cyclotomic n ℚ ∣ y) :
    ∃ z : ℚ[X], (⇑(expand ℚ 2) : ℚ[X] → ℚ[X])^[j] (cyclotomic n ℚ ^ t * y)
      = cyclotomic n ℚ ^ t * z ∧ ¬ cyclotomic n ℚ ∣ z := by
  induction j generalizing y with
  | zero => exact ⟨y, by simp, hy⟩
  | succ j ih =>
    obtain ⟨z, hz, hnz⟩ := expand_two_pow_mul hn hpos t hy
    obtain ⟨w, hw, hnw⟩ := ih hnz
    exact ⟨w, by rw [Function.iterate_succ_apply, hz, hw], hnw⟩

end DartLean
