module

public import DartLean.Slop.Modules.Coherent
public import DartLean.Slop.RingProperties.P_87.Def
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import DartLean.Slop.Rings.R_169.Structure

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

theorem constantCoeff_Φ_169 (r : R_169) : constantCoeff (Φ_169 r) = ε r := by
  obtain ⟨q, rfl⟩ := π_169_surjective r
  have h : (constantCoeff : MvPolynomial ℕ ℚ →+* ℚ).comp
      (MvPolynomial.aeval spec_169 : D_169 →ₐ[ℚ] MvPolynomial ℕ ℚ).toRingHom
      = (constantCoeff : D_169 →+* ℚ) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
    · simp
    · cases v <;> simp [spec_169]
  rw [Φ_169_π, ε_π, ← constantCoeff_f_169]
  exact congrArg (fun φ : D_169 →+* ℚ => φ (f_169 q)) h

/-- The augmentation ideal of `ℚ[x₀, x₁, …]` is not finitely generated: finitely many generators
involve only `x₀, …, x_{M-1}`, and `x_M ∉ (x₀, …, x_{M-1})`. -/
theorem not_fg_of_X_mem {J : Ideal (MvPolynomial ℕ ℚ)} (hJ : J ≤ RingHom.ker constantCoeff)
    (hX : ∀ n, X n ∈ J) : ¬ J.FG := by
  classical
  rintro ⟨G, hG⟩
  set M := (G.biUnion fun g => g.vars).sup id + 1
  have hle : J ≤ Ideal.span (X '' {i | i < M}) := by
    rw [← hG, Ideal.span_le]
    intro g hg
    have hg0 : constantCoeff g = 0 := hJ (hG ▸ Ideal.subset_span hg)
    rw [SetLike.mem_coe, mem_ideal_span_X_image]
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (MvPolynomial.mem_support_iff.mp hm) (by simpa [constantCoeff_eq] using hg0)
    obtain ⟨i, hi⟩ : ∃ i, i ∈ m.support := by
      by_contra h
      push Not at h
      exact hm0 (Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem h))
    refine ⟨i, ?_, Finsupp.mem_support_iff.mp hi⟩
    have hiv : i ∈ g.vars := (mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩
    have : i ≤ (G.biUnion fun g => g.vars).sup id :=
      Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨g, hg, hiv⟩)
    change i < M
    omega
  have hXM := hle (hX M)
  rw [mem_ideal_span_X_image] at hXM
  obtain ⟨i, hi, hne⟩ := hXM (Finsupp.single M 1) (by simp [X, support_monomial])
  rw [Finsupp.single_apply] at hne
  split_ifs at hne with h
  · exact absurd (h ▸ hi : M < M) (lt_irrefl M)
  · exact hne rfl

/-- The annihilator of `γ` is the augmentation ideal `ker ε`, which is not finitely generated. -/
theorem not_fg_leftAnnihilator_γ : ¬ (leftAnnihilator ({γ_R169} : Set R_169)).FG := by
  intro h
  refine not_fg_of_X_mem (J := Ideal.map Φ_169 (leftAnnihilator ({γ_R169} : Set R_169)))
    ?_ (fun n => ?_) (h.map Φ_169)
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [mem_leftAnnihilator_singleton, mul_γ] at hr
    rw [Ideal.mem_comap, RingHom.mem_ker, constantCoeff_Φ_169]
    exact κ_mul_γ_eq_zero hr
  · have hmem : π_169 (X (.b n)) ∈ leftAnnihilator ({γ_R169} : Set R_169) := by
      rw [mem_leftAnnihilator_singleton, mul_γ, ε_b, map_zero, zero_mul]
    have := Ideal.mem_map_of_mem Φ_169 hmem
    rwa [Φ_169_π, ψ_169_b] at this

end R_169

/-- **`RING_000169` is not left coherent** (`PROP_000087`).  Over a coherent ring the annihilator
of an element is finitely generated, but `ann(γ) = ker ε` maps onto the augmentation ideal of
`ℚ[x₀, x₁, …]` under `Φ_169`, which is not finitely generated. -/
@[dart_ring_property]
theorem not_P_87_left_R_169 : ¬ P_87.left R_169 := fun h =>
  R_169.not_fg_leftAnnihilator_γ (fg_leftAnnihilator_singleton_of_coherent h _)

end DartLean
