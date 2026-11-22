module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Rings.R_100.Primes

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000100 × PROP_000125` (Jacobson): **lacks**

Pick `a ≠ a'` in `I_2` (`|I_2| ≥ 2`).  The prime `p = x_a R` (the extension of the prime
`(x_a) ⊆ P_2`, which misses `S`) lies only in the maximal ideal `Q_2`: a maximal ideal `Q_i ∋ x_a`
has `a ∈ I_i`, so `i = 2`.  Hence the Jacobson radical of `p` is `Q_2 ∋ x_{a'}`, but
`x_{a'} ∉ p` (its contraction is `(x_a)`), so the radical ideal `p` is not an intersection of
maximal ideals. -/

namespace R_100

variable (prm : R_100.Param)

/-- For `s ⊆ I_i`, the prime `(x_j ∣ j ∈ s)` misses `S`. -/
theorem disjoint_S_span {i : ℕ} {s : Set ℕ} (hs : s ⊆ prm.I i) :
    Disjoint (S_100 prm : Set R_100Poly) (Ideal.span (X '' s : Set R_100Poly)) :=
  (disjoint_S_P prm i).mono_right (Ideal.span_mono (Set.image_mono hs))

theorem exists_two_mem_I2 : ∃ a ∈ prm.I 2, ∃ a' ∈ prm.I 2, a ≠ a' := by
  have h := natCast_le_card prm 2
  obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩, hne⟩ := Cardinal.two_le_iff.mp (by exact_mod_cast h)
  exact ⟨a, ha, a', ha', fun h => hne (Subtype.ext h)⟩

end R_100

/-- **`RING_000100` is not a Jacobson ring.** -/
@[dart_ring_property]
theorem not_P_125_R_100 (prm : R_100.Param) : ¬ P_125 (R_100 prm) := by
  rintro ⟨_, hJ⟩
  obtain ⟨a, ha, a', ha', hne⟩ := R_100.exists_two_mem_I2 prm
  set A := algebraMap R_100Poly (R_100 prm)
  set p₀ : Ideal R_100Poly := Ideal.span (X '' {a})
  have hp₀ : p₀.IsPrime := isPrime_span_X_image _
  have hdisj : Disjoint (S_100 prm : Set R_100Poly) p₀ :=
    R_100.disjoint_S_span prm (Set.singleton_subset_iff.mpr ha)
  set p : Ideal (R_100 prm) := p₀.map A
  have hp : p.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (S_100 prm) _ _ hp₀ hdisj
  have hcomap : p.comap A = p₀ := IsLocalization.under_map_of_isPrime_disjoint (S_100 prm) _ hp₀ hdisj
  have hjac : p.jacobson = p := hJ.out hp.isRadical
  have hxa : A (X a) ∈ p := Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨a, rfl, rfl⟩)
  have hmem : A (X a') ∈ p.jacobson := by
    rw [Ideal.jacobson, Submodule.mem_sInf]
    rintro J ⟨hpJ, hJm⟩
    obtain ⟨i, rfl⟩ := R_100.exists_eq_Q_of_isMaximal prm J
    have hi : X a ∈ R_100P prm i := by
      rw [← R_100.comap_Q prm i]; exact hpJ hxa
    obtain rfl := R_100.index_eq prm (R_100.mem_I_of_X_mem_P prm hi) ha
    exact Ideal.mem_map_of_mem _ (R_100.X_mem_P prm ha')
  rw [hjac] at hmem
  have : X a' ∈ p₀ := by rw [← hcomap]; exact hmem
  exact hne (R_100.mem_of_X_mem_span_X_image this).symm

end DartLean
