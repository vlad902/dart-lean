module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

open Finsupp

namespace DartLean

/-! # Exponent vectors of degree `1` and `2`

Elementary bookkeeping used to compute the low-degree homogeneous components of the kernel of a
monomial map (`RING_000169`, Kerr's Goldie ring): a `σ →₀ ℕ` of `Finsupp.degree` `1` is a
`single v 1`, one of degree `2` is a sum `single v 1 + single w 1`, and two such sums agree
exactly when the unordered pairs agree.

Also here: a finite product of monic monomials of `MvPolynomial` is the monomial on the sum of
the exponents (`MvPolynomial.prod_monomial_one`), which turns an `aeval` sending variables to
monomials into a *monomial map* on exponent vectors. -/

namespace R_169

variable {σ : Type*}

/-- An exponent vector of degree `1` is a single variable (`Finsupp.range_single_one`). -/
theorem exists_eq_single_of_degree_eq_one {d : σ →₀ ℕ} (h : d.degree = 1) :
    ∃ v, d = Finsupp.single v 1 := by
  have : d ∈ {e : σ →₀ ℕ | e.degree = 1} := h
  rw [← Finsupp.range_single_one] at this
  obtain ⟨v, hv⟩ := this
  exact ⟨v, hv.symm⟩

/-- An exponent vector of degree `2` is a product of two variables. -/
theorem exists_eq_single_add_single_of_degree_eq_two {d : σ →₀ ℕ} (h : d.degree = 2) :
    ∃ v w, d = Finsupp.single v 1 + Finsupp.single w 1 := by
  classical
  have hd0 : d ≠ 0 := by
    intro hc
    rw [hc] at h
    simp at h
  obtain ⟨v, hv⟩ : ∃ v, v ∈ d.support := by
    by_contra hc
    push Not at hc
    exact hd0 (Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem hc))
  have hle : Finsupp.single v 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))
  set d' := d - Finsupp.single v 1 with hd'
  have hsum : d' + Finsupp.single v 1 = d := tsub_add_cancel_of_le hle
  have hdeg : d'.degree = 1 := by
    have := congrArg Finsupp.degree hsum
    rw [map_add, Finsupp.degree_single, h] at this
    omega
  obtain ⟨w, hw⟩ := exists_eq_single_of_degree_eq_one hdeg
  exact ⟨w, v, by rw [← hsum, hw]⟩

/-- Two "quadratic monomials" agree exactly when the unordered pairs of variables agree. -/
theorem single_add_single_eq_iff (v w v' w' : σ) :
    (Finsupp.single v 1 + Finsupp.single w 1 : σ →₀ ℕ)
        = Finsupp.single v' 1 + Finsupp.single w' 1 ↔
      (v = v' ∧ w = w') ∨ (v = w' ∧ w = v') := by
  constructor
  · intro h
    have hvv : v = v' ∨ v = w' := by
      by_contra hc
      push Not at hc
      have hv := congrArg (fun (t : σ →₀ ℕ) => t v) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hc.1, Finsupp.single_eq_of_ne hc.2] at hv
      omega
    rcases hvv with rfl | rfl
    · exact Or.inl ⟨rfl, Finsupp.single_left_injective one_ne_zero (add_left_cancel h)⟩
    · refine Or.inr ⟨rfl, ?_⟩
      rw [add_comm (Finsupp.single v' 1)] at h
      exact Finsupp.single_left_injective one_ne_zero (add_left_cancel h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

/-- The `z`-component splits off: if `s` and `s'` do not involve `z`, then
`n • single z 1 + s = n' • single z 1 + s'` forces `n = n'` and `s = s'`. -/
theorem nsmul_single_add_eq {z : σ} {n n' : ℕ} {s s' : σ →₀ ℕ}
    (hs : s z = 0) (hs' : s' z = 0)
    (h : n • Finsupp.single z 1 + s = n' • Finsupp.single z 1 + s') : n = n' ∧ s = s' := by
  have hz := congrArg (fun (t : σ →₀ ℕ) => t z) h
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one, hs, hs', add_zero] at hz
  refine ⟨hz, ?_⟩
  rw [hz] at h
  exact add_left_cancel h

end R_169

namespace R_169

open MvPolynomial

/-- A finite product of monic monomials is the monomial at the sum of the exponents. -/
theorem prod_monomial_one {σ R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (g : ι → (σ →₀ ℕ)) :
    ∏ i ∈ s, (monomial (g i) (1 : R)) = monomial (∑ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]

end R_169

end DartLean
