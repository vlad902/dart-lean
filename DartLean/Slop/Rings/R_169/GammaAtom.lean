module

public import DartLean.Slop.Rings.R_169.Gamma
public import DartLean.Slop.Triangular.TriangularSocle

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-! # The minimal ideal `R·γ` of `RING_000169`

J. W. Kerr, *An example of a Goldie ring whose matrix ring is not Goldie*, J. Algebra **61**
(1979) 590–592, p. 591: `R·γ = ℚ·γ` (`R_169.π_mul_γ`) is nonzero (`R_169.γ_R169_ne_zero`) and
therefore a minimal ideal (`R_169.isAtom_span_γ`). -/

/-- **Every positive-degree multiple of `γ₀₀` lies in `I`.**  Writing `p` with zero constant term
as a sum of monomials `monomial d c` with `d ≠ 0`, each `(monomial d c) · γ₀₀` is a homogeneous
element of `P = ker f` of degree `deg d + 2 ≥ 3`, hence one of Kerr's generators. -/
theorem mul_γ_mem_I_of_constantCoeff_eq_zero {p : T169sub} (hp : constantCoeff p = 0) :
    p * γ_169 0 0 ∈ I_169 := by
  classical
  have hsum : p * γ_169 0 0
      = ∑ d ∈ p.support, (monomial d (p.coeff d) : T169sub) * γ_169 0 0 := by
    rw [← Finset.sum_mul, ← p.as_sum]
  rw [hsum]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [MvPolynomial.mem_support_iff] at hd
    exact hd (by simpa [constantCoeff_eq] using hp)
  have hdeg : Finsupp.degree d ≠ 0 := fun h => hd0 ((Finsupp.degree_eq_zero_iff d).mp h)
  refine Ideal.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ?_))))
  simp only [Set.mem_iUnion]
  exact ⟨Finsupp.degree d + 2, by omega,
    Ideal.mul_mem_left _ _ (γ_169_mem 0 0),
    (isHomogeneous_monomial _ rfl).mul (γ_isHomogeneous 0 0)⟩

/-- **Multiplication by `γ` factors through the constant term**: `π(q) · γ = π(C (q(0))) · γ`.
So the principal ideal `R·γ` is the one-dimensional `ℚ`-subspace spanned by `γ` — DART's
*"`P̄` as an ideal is a one dimensional subspace"*. -/
theorem π_mul_γ (q : T169sub) :
    π_169 q * γ_R169 = π_169 (C (constantCoeff q)) * γ_R169 := by
  rw [γ_R169, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, ← sub_mul,
    π_169, Ideal.Quotient.eq_zero_iff_mem]
  exact mul_γ_mem_I_of_constantCoeff_eq_zero (by simp)

/-- **`R·γ` is a minimal ideal of `R_169`.**  Every nonzero element of `R·γ` is `c·γ` for a
nonzero rational `c`, and `c⁻¹` brings `γ` back. -/
theorem isAtom_span_γ : IsAtom (Ideal.span ({γ_R169} : Set R_169)) := by
  refine isAtom_span_singleton γ_R169_ne_zero fun y hy hy0 => ?_
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨q, rfl⟩ := π_169_surjective r
  rw [π_mul_γ q] at hr
  set c : ℚ := constantCoeff q with hc
  have hcne : c ≠ 0 := by
    rintro h
    rw [h] at hr
    simp only [map_zero, zero_mul] at hr
    exact hy0 hr.symm
  refine Ideal.mem_span_singleton'.mpr ⟨π_169 (C c⁻¹), ?_⟩
  rw [← hr, ← mul_assoc, ← map_mul, ← C_mul, inv_mul_cancel₀ hcne, C_1, map_one, one_mul]

end R_169

end DartLean
