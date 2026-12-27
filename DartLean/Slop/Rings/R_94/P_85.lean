module

public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.Rings.R_94.Monomials

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_94

/-- The exponent vector of the socle monomial `x_n x_{n+1} ⋯ x_{2n}` (0-based indices). -/
noncomputable def dd (n : ℕ) : ℕ →₀ ℕ := ∑ i ∈ Finset.Icc n (2 * n), Finsupp.single i 1

theorem dd_apply (n i : ℕ) : dd n i = if i ∈ Finset.Icc n (2 * n) then 1 else 0 := by
  simp [dd, sum_apply, Finsupp.single_apply]

theorem dd_injective : Function.Injective dd := by
  intro m n h
  have h1 := DFunLike.congr_fun h m
  have h2 := DFunLike.congr_fun h n
  rw [dd_apply, dd_apply] at h1 h2
  simp only [Finset.mem_Icc] at h1 h2
  split_ifs at h1 h2 <;> omega

/-- No generator of `I_94` divides `x^{dd n}`. -/
theorem dd_not_divisible (n : ℕ) : ¬ ∃ e ∈ T94set, e ≤ dd n := by
  rintro ⟨e, he, hle⟩
  rcases he with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · have := hle i
    rw [dd_apply] at this
    simp only [Finsupp.single_eq_same] at this
    split_ifs at this <;> omega
  · have hi := hle i
    have hj := hle j
    simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply, dd_apply, Finset.mem_Icc] at hi hj
    split_ifs at hi hj <;> omega

/-- Every `x_j` times `x^{dd n}` is divisible by a generator. -/
theorem dd_socle (n : ℕ) : ∀ j : ℕ, ∃ e ∈ T94set, e ≤ Finsupp.single j 1 + dd n := by
  intro j
  by_cases hj : j ∈ Finset.Icc n (2 * n)
  · refine ⟨Finsupp.single j 2, Or.inl ⟨j, rfl⟩, ?_⟩
    intro k
    simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply, dd_apply]
    by_cases hk : j = k
    · subst hk; simp [hj]
    · simp [Ne.symm hk]
  · rw [Finset.mem_Icc] at hj
    by_cases hlt : j < n
    · refine ⟨Finsupp.single j 1 + Finsupp.single (2 * n) 1, Or.inr ⟨j, 2 * n, by omega, rfl⟩, ?_⟩
      intro k
      simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply, dd_apply, Finset.mem_Icc]
      by_cases h1 : k = j <;> by_cases h2 : k = 2 * n <;> simp [h1, h2] <;> split_ifs <;> omega
    · refine ⟨Finsupp.single n 1 + Finsupp.single j 1, Or.inr ⟨n, j, by omega, rfl⟩, ?_⟩
      intro k
      simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply, dd_apply, Finset.mem_Icc]
      by_cases h1 : k = n <;> by_cases h2 : k = j <;> simp [h1, h2] <;> split_ifs <;> omega

/-- The socle element `x^{dd n}` of `R_94`. -/
noncomputable def ss (n : ℕ) : R_94 := π_94 (monomial (dd n) 1)

theorem ss_ne_zero (n : ℕ) : ss n ≠ 0 := monomial_ne_zero_of_94 (dd_not_divisible n)

/-- `r · x^{dd n} = φ(r) · x^{dd n}`. -/
theorem mul_ss (r : R_94) (n : ℕ) : r * ss n = π_94 (C (φ_94 r)) * ss n := by
  obtain ⟨f, rfl⟩ := π_94_surjective r
  have h := mul_monomial_eq_zero (z := f - C (constantCoeff f)) (by simp) (dd_socle n)
  rw [map_sub, sub_mul, sub_eq_zero] at h
  rw [ss, φ_94_π]
  exact h

/-- The coefficient of `x^{dd n}`, as an additive map on `R_94`. -/
noncomputable def ell (n : ℕ) : R_94 →+ ℚ :=
  QuotientAddGroup.lift I_94.toAddSubgroup
    ((MvPolynomial.coeffAddMonoidHom (dd n)))
    (fun _ hf => coeff_eq_zero_of_mem_I_94 hf (dd_not_divisible n))

theorem ell_π (n : ℕ) (f : S_94) : ell n (π_94 f) = f.coeff (dd n) := rfl

theorem ell_mul_ss (n m : ℕ) (r : R_94) : ell n (r * ss m) = if m = n then φ_94 r else 0 := by
  rw [mul_ss, ss, ← map_mul, ell_π, C_mul_monomial, mul_one, coeff_monomial]
  by_cases h : m = n
  · subst h; simp
  · have : dd m ≠ dd n := fun h' => h (dd_injective h')
    simp [Ne.symm this, h]

theorem not_P_85_left : ¬ P_85.left R_94 := by
  intro h
  refine h ⟨fun n => Submodule.span R_94 {ss n}, fun n hn => ss_ne_zero n ?_, ?_⟩
  · exact Submodule.span_singleton_eq_bot.mp hn |>.symm ▸ rfl
  · intro n
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have key : ell n (a • ss n) = φ_94 a := by
      rw [smul_eq_mul, ell_mul_ss]; simp
    have hz : ell n (a • ss n) = 0 := by
      refine Submodule.iSup_induction (fun j => ⨆ (_ : j ≠ n), Submodule.span R_94 {ss j})
        (motive := fun y => ell n y = 0) hx' ?_ (map_zero _)
        (fun y z hy hz => by rw [map_add, hy, hz, add_zero])
      intro j y hy
      by_cases hj : j = n
      · subst hj
        rw [iSup_neg (not_not.mpr rfl), Submodule.mem_bot] at hy
        subst hy; exact map_zero _
      · rw [iSup_pos hj] at hy
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [smul_eq_mul, ell_mul_ss]; simp [hj]
    rw [key] at hz
    rw [smul_eq_mul, mul_ss, hz]
    simp

end R_94

/-- `RING_000094` lacks finite uniform dimension on the right (`PROP_000085`): the socle monomials
`x_n x_{n+1} ⋯ x_{2n}` (DART's `x_{[m, 2m-1]}`) span an infinite independent family of minimal
ideals.  `R_94` is commutative, so the left statement `R_94.not_P_85_left` transfers. -/
@[dart_ring_property]
theorem not_P_85_right_R_94 : ¬ P_85.right R_94 := fun h =>
  R_94.not_P_85_left (P_85.well_defined (RingEquiv.toOpposite R_94).symm h)

end DartLean
