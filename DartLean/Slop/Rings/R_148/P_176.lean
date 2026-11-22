module

public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.Rings.R_148.Coeff
public import DartLean.Slop.Rings.R_22.Properties

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # `RING_000148` is left semi-Noetherian (`PROP_000176`)

`R = T[Y; σ]`
has the `ℚ`-basis `x^β Yʲ` (`β` progression-free), graded by total degree `|β| + j` with
`R₀ = ℚ` (the shift preserves degree).  Given a nonzero left ideal `N`, let `d` be the least
total degree of a monomial occurring in an element of `N`, and pick `n₀ ∈ N` with a nonzero
coefficient at `x^α Y^k`, `|α| + k = d`.  The functional `θ(n) = cT_α(n_k)` satisfies
`θ(r n) = ε(r) θ(n)` for `n ∈ N` (`ε` = total augmentation `R → ℚ`): a positive-degree monomial
of `r` times a monomial of `n` (degree `≥ d`) has degree `> d`.  So `{n ∈ N | θ n = 0}` is a
maximal submodule of `N` (`exists_cover_of_character`, in `Rings/R_22/Properties.lean`). -/

namespace R_148

open DartLean.SkewPolynomial

/-- The total augmentation `R → ℚ`. -/
noncomputable def eps : SkewPolynomial R_158 →+* ℚ :=
  constantCoeffQuot.comp constantCoeffHom

theorem eps_surjective : Function.Surjective eps := fun q =>
  ⟨SkewPolynomial.C (R_158.mk (MvPolynomial.C q)), by
    rw [eps, RingHom.comp_apply, constantCoeffHom_apply, SkewPolynomial.coeff_C_zero,
      constantCoeffQuot_mk, constantCoeff_C]⟩

/-- **The character identity**: if no element of `N` has a monomial of total degree
`< |α| + k`, then `θ(r n) = ε(r) θ(n)`. -/
theorem cT_coeff_mul_of_low {α : ℤ →₀ ℕ} (hα : ProgFree α) {k : ℕ}
    (r n : SkewPolynomial R_158)
    (hn : ∀ j (γ : ℤ →₀ ℕ), γ.degree + j < α.degree + k → cT γ (n.coeff j) = 0) :
    cT α ((r * n).coeff k) = eps r * cT α (n.coeff k) := by
  rw [DartLean.SkewPolynomial.coeff_mul, cT_sum, Finset.sum_eq_single (0, k)]
  · rw [Function.iterate_zero, id, cT_mul_of_low_right hα _ _ (fun γ hγ => hn k γ (by omega)),
      cT_zero_eq]
    rfl
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    simp only at hij hne
    have hi : 1 ≤ i := by
      by_contra h
      exact hne (by rw [show i = 0 by omega, show j = k by omega])
    rw [cT_mul hα]
    refine Finset.sum_eq_zero fun βγ hβγ => ?_
    rw [Finset.mem_antidiagonal] at hβγ
    rw [cT_phi_iterate, hn j _ ?_, mul_zero]
    rw [degree_shift]
    have := congrArg Finsupp.degree hβγ
    rw [map_add] at this
    omega
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) h

end R_148

open R_148 DartLean.SkewPolynomial in
/-- **`RING_000148` is left semi-Noetherian** (`PROP_000176`, `has:2`). -/
@[dart_ring_property]
theorem P_176_left_R_148 : P_176.left R_148 := by
  change ∀ N : Ideal (SkewPolynomial R_158), N ≠ ⊥ → ∃ M : Ideal (SkewPolynomial R_158),
    M ≤ N ∧ M ≠ N ∧ ∀ M' : Ideal (SkewPolynomial R_158), M ≤ M' → M' ≤ N → M' = M ∨ M' = N
  intro N hN
  classical
  have hP : ∃ d : ℕ, ∃ n ∈ N, ∃ k, ∃ β : ℤ →₀ ℕ, ProgFree β ∧ β.degree + k = d ∧
      cT β (n.coeff k) ≠ 0 := by
    obtain ⟨n, hnN, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    obtain ⟨k, hk⟩ := DartLean.SkewPolynomial.exists_coeff_ne_zero hn0
    obtain ⟨β, hβ, hne⟩ := exists_cT_ne_zero hk
    exact ⟨_, n, hnN, k, β, hβ, rfl, hne⟩
  obtain ⟨n0, hn0N, k0, α, hα, hαd, hne⟩ := Nat.find_spec hP
  have hlow : ∀ n ∈ N, ∀ j (γ : ℤ →₀ ℕ), γ.degree + j < α.degree + k0 →
      cT γ (n.coeff j) = 0 := by
    intro n hn j γ hγ
    by_contra hc
    have hγpf : ProgFree γ := by
      by_contra hpf
      exact hc (cT_of_not hpf _)
    exact Nat.find_min hP (hαd ▸ hγ) ⟨n, hn, j, γ, hγpf, rfl, hc⟩
  exact exists_cover_of_character eps eps_surjective (fun n => cT α (n.coeff k0)) N
    (fun a _ b _ => by rw [SkewPolynomial.coeff_add, cT_add])
    (fun r n hn => cT_coeff_mul_of_low hα r n (hlow n hn)) hn0N hne

end DartLean
