module

public import DartLean.Slop.Rings.R_169.MonomialMap

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-! # `P = ker f` is homogeneous, and `P₀ = P₁ = 0`

Since `f` is a monomial map whose exponent map `μ` preserves the degree
(`R_169.degree_eq_of_μ_eq`), the fibres of `μ` never mix degrees, so killing a polynomial kills
each of its homogeneous components: `P` is a homogeneous ideal, exactly as Kerr says
(J. Algebra **61** (1979) 590–592, p. 591: *"`P = ker f` … is homogeneous since `f` is a graded
homomorphism"*).

The same fibre computation gives the two trivial components `P₀ = P₁ = 0` ("`f` maps monomials
to monomials", *ibid.*): `μ` is injective on the exponent vectors of degree `≤ 1`, so a
polynomial of degree `≤ 1` in the kernel has all coefficients zero. -/

/-- The exponent vectors in the support of a homogeneous polynomial have the stated degree. -/
theorem degree_of_mem_support {q : T169sub} {n : ℕ} (hq : q.IsHomogeneous n)
    {d : VarT169 →₀ ℕ} (hd : d ∈ q.support) : d.degree = n := by
  by_contra hc
  exact MvPolynomial.mem_support_iff.mp hd (hq.coeff_eq_zero hc)

/-- If all the monomials of `q` lie in *distinct* fibres of `μ`, then `f q = 0` forces `q = 0`.
This is the only way `P` is ever used below. -/
theorem eq_zero_of_μ_injOn {q : T169sub} (hf : f_169 q = 0)
    (hinj : ∀ d ∈ q.support, ∀ d' ∈ q.support, μ_169 d' = μ_169 d → d' = d) : q = 0 := by
  classical
  by_contra hq
  obtain ⟨d, hd⟩ : ∃ d, d ∈ q.support := by
    by_contra hc
    push Not at hc
    exact hq (MvPolynomial.ext _ _ fun d => by
      simpa using MvPolynomial.notMem_support_iff.mp (hc d))
  have h0 : ∑ d' ∈ q.support, (if μ_169 d' = μ_169 d then q.coeff d' else 0) = 0 := by
    rw [← coeff_f_169, hf]; simp
  rw [Finset.sum_eq_single d
      (fun d' hd' hne => ite_eq_right fun hc => absurd (hinj d hd d' hd' hc) hne)
      (fun hc => absurd hd hc)] at h0
  exact MvPolynomial.mem_support_iff.mp hd (by simpa using h0)

/-- **`P = ker f` is a homogeneous ideal.** -/
theorem f_169_homogeneousComponent {p : T169sub} (hp : f_169 p = 0) (n : ℕ) :
    f_169 (homogeneousComponent n p) = 0 := by
  classical
  ext e
  rw [AddMonoidAlgebra.coeff_zero]
  have hfilter : f_169 (homogeneousComponent n p)
      = ∑ d ∈ p.support.filter (fun d => d.degree = n), monomial (μ_169 d) (p.coeff d) := by
    rw [homogeneousComponent_apply, map_sum]
    exact Finset.sum_congr rfl fun d _ => f_169_monomial d _
  rw [hfilter, MvPolynomial.coeff_sum]
  simp_rw [coeff_monomial]
  have hall : ∑ d ∈ p.support, (if e = μ_169 d then p.coeff d else 0) = 0 := by
    rw [show (∑ d ∈ p.support, if e = μ_169 d then p.coeff d else 0)
        = ∑ d ∈ p.support, if μ_169 d = e then p.coeff d else 0 from
      Finset.sum_congr rfl fun d _ => if_congr eq_comm rfl rfl,
      ← coeff_f_169, hp]
    simp
  by_cases hcase : ∃ d₀ ∈ p.support.filter (fun d => d.degree = n), e = μ_169 d₀
  · obtain ⟨d₀, hd₀, hd₀e⟩ := hcase
    have hn : d₀.degree = n := (Finset.mem_filter.mp hd₀).2
    have hsub : ∑ d ∈ p.support.filter (fun d => d.degree = n),
          (if e = μ_169 d then p.coeff d else 0)
        = ∑ d ∈ p.support, (if e = μ_169 d then p.coeff d else 0) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hdf => ?_
      refine ite_eq_right fun hde => absurd (Finset.mem_filter.mpr ⟨hd, ?_⟩) hdf
      rw [degree_eq_of_μ_eq (hde.symm.trans hd₀e), hn]
    rw [hsub]; exact hall
  · push Not at hcase
    exact Finset.sum_eq_zero fun d hd => ite_eq_right fun hc => absurd hc (hcase d hd)

theorem homogeneousComponent_mem_Pker {p : T169sub} (hp : p ∈ Pker_169) (n : ℕ) :
    homogeneousComponent n p ∈ Pker_169 := by
  rw [Pker_169, RingHom.mem_ker] at hp ⊢
  exact f_169_homogeneousComponent hp n

/-! ### `P₁ = 0` -/

/-- A homogeneous polynomial of degree `1` in `P` is zero: `μ` is injective on single
variables. -/
theorem eq_zero_of_isHomogeneous_one {q : T169sub} (hq : q.IsHomogeneous 1)
    (hf : f_169 q = 0) : q = 0 := by
  classical
  refine eq_zero_of_μ_injOn hf fun d hd d' hd' hμ => ?_
  obtain ⟨v, rfl⟩ := R_169.exists_eq_single_of_degree_eq_one (degree_of_mem_support hq hd)
  obtain ⟨v', rfl⟩ := R_169.exists_eq_single_of_degree_eq_one (degree_of_mem_support hq hd')
  rw [μ_169_single, μ_169_single] at hμ
  rw [ν_169_eq_iff hμ]

end R_169

end DartLean
