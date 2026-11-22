module

public import DartLean.Slop.Rings.R_159.Frobenius

@[expose] public section

namespace DartLean

/-! # `⋀(V)` is free as a right `⋀(V_T)`-module

For a finite `T ⊆ ℕ`, every `x ∈ ⋀(V)` is `∑_u E u · m_u` over finite `u` disjoint from `T` with
`m_u ∈ M159 T = ⋀(V_T)` (`sum_E_mul_slice159`), and such an expression is unique
(`eq_zero_of_sum_E_mul159`).  This is the flatness behind coherence (`P_87`). -/

/-- The sign in `E (s \ T) · E (s ∩ T) = c · E s`. -/
noncomputable def c159 (s T : Finset ℕ) : ℚ :=
  basis159.repr (E159 (s \ T) * E159 (s ∩ T)) s

theorem split159 (s T : Finset ℕ) :
    E159 (s \ T) * E159 (s ∩ T) = c159 s T • E159 s ∧ c159 s T ≠ 0 := by
  obtain ⟨c, hc, hcm⟩ := E159_mul_of_disjoint (Finset.disjoint_sdiff_inter s T)
  rw [Finset.sdiff_union_inter] at hcm
  have : c159 s T = c := by
    rw [c159, hcm, map_smul, repr_E159]; simp
  rw [this]
  exact ⟨hcm, hc⟩

/-- The `u`-slice of `x`: the `⋀(V_T)`-coefficient of `E u`. -/
noncomputable def slice159 (T u : Finset ℕ) (x : R_159) : R_159 :=
  ∑ s ∈ (basis159.repr x).support with s \ T = u,
    (basis159.repr x s * (c159 s T)⁻¹) • E159 (s ∩ T)

theorem slice159_mem (T u : Finset ℕ) (x : R_159) : slice159 T u x ∈ M159 T :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (E159_mem_M159 Finset.inter_subset_right)

theorem sum_E_mul_slice159 (T : Finset ℕ) (x : R_159) (U : Finset (Finset ℕ))
    (hU : ∀ s ∈ (basis159.repr x).support, s \ T ∈ U) :
    ∑ u ∈ U, E159 u * slice159 T u x = x := by
  classical
  have h : ∀ u ∈ U, E159 u * slice159 T u x
      = ∑ s ∈ (basis159.repr x).support with s \ T = u, basis159.repr x s • E159 s := by
    intro u _
    rw [slice159, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_filter] at hs
    rw [mul_smul_comm, ← hs.2, (split159 s T).1, smul_smul, mul_assoc,
      inv_mul_cancel₀ (split159 s T).2, mul_one]
  rw [Finset.sum_congr rfl h, Finset.sum_fiberwise_of_maps_to hU]
  exact basis159_sum_repr x

theorem repr_E_mul_E159_eq_zero {u t w : Finset ℕ} (h : w ≠ u ∪ t) :
    basis159.repr (E159 u * E159 t) w = 0 := by
  by_cases hd : Disjoint u t
  · obtain ⟨c, _, hcm⟩ := E159_mul_of_disjoint hd
    rw [hcm, map_smul, repr_E159]
    simp [Ne.symm h]
  · rw [E159_mul_of_not_disjoint hd]; simp

theorem union_inj159 {T u u' t t' : Finset ℕ} (hu : Disjoint u T) (hu' : Disjoint u' T)
    (ht : t ⊆ T) (ht' : t' ⊆ T) (h : u ∪ t = u' ∪ t') : u = u' ∧ t = t' := by
  have key : ∀ i, (i ∈ u ↔ i ∈ u') ∧ (i ∈ t ↔ i ∈ t') := by
    intro i
    have hi := congrArg (i ∈ ·) h
    simp only [Finset.mem_union, eq_iff_iff] at hi
    by_cases hiT : i ∈ T
    · have h1 : i ∉ u := fun h => Finset.disjoint_left.mp hu h hiT
      have h2 : i ∉ u' := fun h => Finset.disjoint_left.mp hu' h hiT
      exact ⟨by simp [h1, h2], by tauto⟩
    · have h1 : i ∉ t := fun h => hiT (ht h)
      have h2 : i ∉ t' := fun h => hiT (ht' h)
      exact ⟨by tauto, by simp [h1, h2]⟩
  exact ⟨Finset.ext fun i => (key i).1, Finset.ext fun i => (key i).2⟩

/-- **Uniqueness of the decomposition.** -/
theorem eq_zero_of_sum_E_mul159 {T : Finset ℕ} (U : Finset (Finset ℕ))
    (hU : ∀ u ∈ U, Disjoint u T) (z : Finset ℕ → R_159) (hz : ∀ u ∈ U, z u ∈ M159 T)
    (h : ∑ u ∈ U, E159 u * z u = 0) : ∀ u ∈ U, z u = 0 := by
  classical
  intro u0 hu0
  apply basis159.repr.injective
  ext t
  rw [map_zero, Finsupp.zero_apply]
  by_cases htT : t ⊆ T
  · have hexp : ∀ u, basis159.repr (E159 u * z u) (u0 ∪ t)
        = ∑ t' ∈ (basis159.repr (z u)).support,
            basis159.repr (z u) t' * basis159.repr (E159 u * E159 t') (u0 ∪ t) := by
      intro u
      conv_lhs => rw [← basis159_sum_repr (z u)]
      rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hc := congrArg (fun x => basis159.repr x (u0 ∪ t)) h
    simp only [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply] at hc
    simp only [hexp] at hc
    rw [Finset.sum_eq_single u0] at hc
    · by_cases hts : t ∈ (basis159.repr (z u0)).support
      · rw [Finset.sum_eq_single t] at hc
        · obtain ⟨c, hc0, hcm⟩ := E159_mul_of_disjoint
            (Finset.disjoint_of_subset_right htT (hU u0 hu0))
          rw [hcm, map_smul, repr_E159] at hc
          simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hc
          exact (mul_eq_zero.mp hc).resolve_right hc0
        · intro t' ht' hne
          rw [repr_E_mul_E159_eq_zero, mul_zero]
          intro heq
          exact hne (union_inj159 (hU u0 hu0) (hU u0 hu0) htT
            (mem_M159_iff.mp (hz u0 hu0) t' ht') heq).2.symm
        · intro h'; exact absurd hts h'
      · exact Finsupp.notMem_support_iff.mp hts
    · intro u hu hne
      refine Finset.sum_eq_zero fun t' ht' => ?_
      rw [repr_E_mul_E159_eq_zero, mul_zero]
      intro heq
      exact hne (union_inj159 (hU u hu) (hU u0 hu0) (mem_M159_iff.mp (hz u hu) t' ht') htT
        heq.symm).1
    · intro h'; exact absurd hu0 h'
  · by_contra hne
    exact htT (mem_M159_iff.mp (hz u0 hu0) t (Finsupp.mem_support_iff.mpr hne))

end DartLean
