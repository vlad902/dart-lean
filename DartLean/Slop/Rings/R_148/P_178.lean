module

public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Rings.R_148.Base

@[expose] public section

namespace DartLean

/-- **`RING_000148` is not subdirectly irreducible** (`PROP_000178`, `lacks:0`): for a nonzero `f`
of degree `d`, the two-sided ideal `{z | coeff z n = 0 ∀ n ≤ d}` is nonzero (it contains
`Y^{d+1}`) but misses `f`. -/
@[dart_ring_property]
theorem not_P_178_R_148 : ¬ P_178 R_148 := by
  rintro ⟨I, hI, hmin⟩
  obtain ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ (0 : SkewPolynomial R_158) := by
    by_contra hcon
    push Not at hcon
    exact hI (TwoSidedIdeal.ext fun x => ⟨fun hx => by simpa using hcon x hx, fun hx => by
      rw [TwoSidedIdeal.mem_bot] at hx
      rw [hx]; exact I.zero_mem⟩)
  set d := DartLean.SkewPolynomial.natDegree f with hd
  let J : TwoSidedIdeal (SkewPolynomial R_158) :=
    TwoSidedIdeal.mk' {z | ∀ n ≤ d, SkewPolynomial.coeff z n = 0}
      (fun n _ => SkewPolynomial.coeff_zero n)
      (fun hx hy n hn => by simp [SkewPolynomial.coeff_add, hx n hn, hy n hn])
      (fun hx n hn => by simp [SkewPolynomial.coeff_neg, hx n hn])
      (fun {x y} hy n hn => by
        rw [DartLean.SkewPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ij hij => ?_
        have hj : ij.2 ≤ d := by
          have := Finset.mem_antidiagonal.mp hij; omega
        rw [hy ij.2 hj, R_148.phi_iterate_zero, mul_zero])
      (fun {x y} hx n hn => by
        rw [DartLean.SkewPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ij hij => ?_
        have hi : ij.1 ≤ d := by
          have := Finset.mem_antidiagonal.mp hij; omega
        rw [hx ij.1 hi, zero_mul])
  have hJ : J ≠ ⊥ := by
    intro hJb
    have hmem : SkewPolynomial.monomial (d + 1) (1 : R_158) ∈ J := by
      refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun n hn => ?_
      rw [SkewPolynomial.coeff_monomial]
      split_ifs with h
      · omega
      · rfl
    rw [hJb, TwoSidedIdeal.mem_bot] at hmem
    exact one_ne_zero ((SkewPolynomial.monomial_eq_zero_iff _ _).mp hmem)
  have hfJ : f ∈ J := hmin J hJ hfI
  have h0 := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp hfJ d le_rfl
  exact DartLean.SkewPolynomial.leadingCoeff_ne_zero hf0 h0

end DartLean
