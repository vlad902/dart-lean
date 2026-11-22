module

public import DartLean.Slop.Rings.R_159.NormalForm
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace DartLean

/-! # Finite Grassmann subalgebras of `RING_000159` are Frobenius

For a finite `T ⊆ ℕ`, `M159 T = span {E s | s ⊆ T} = ⋀(span {eᵢ | i ∈ T})` is a finite-dimensional
subalgebra, and the "top coefficient" `x ↦ [E T] x` gives a nondegenerate pairing
`(x, m) ↦ [E T](x m)` on it (`exists_top_mul_ne_zero_159`: the coefficient of `E T` in
`w · E (T \ s)` is `± w_s`).  By dimension count every functional on `M159 T` is `[E T](x ·)`,
which yields the double-annihilator property `r(l(a)) = aR` (`exists_eq_mul_of_lAnn_159`). -/

/-- `⋀(span {eᵢ | i ∈ T})` inside `⋀(V)`. -/
noncomputable def M159 (T : Finset ℕ) : Submodule ℚ R_159 :=
  Submodule.span ℚ (basis159 '' ↑T.powerset)

theorem mem_M159_iff {T : Finset ℕ} {x : R_159} :
    x ∈ M159 T ↔ ∀ s ∈ (basis159.repr x).support, s ⊆ T := by
  rw [M159, Module.Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finset.coe_powerset, Set.mem_preimage,
    Set.mem_powerset_iff]
  rfl

theorem E159_mem_M159 {T s : Finset ℕ} (h : s ⊆ T) : E159 s ∈ M159 T :=
  Submodule.subset_span ⟨s, by simpa using h, rfl⟩

theorem mem_M159_sup (x : R_159) : x ∈ M159 ((basis159.repr x).support.sup id) :=
  mem_M159_iff.mpr fun _ hs => Finset.le_sup (f := id) hs

theorem M159_mono {T T' : Finset ℕ} (h : T ⊆ T') : M159 T ≤ M159 T' := by
  intro x hx
  rw [mem_M159_iff] at hx ⊢
  exact fun s hs => (hx s hs).trans h

theorem M159_mul {T : Finset ℕ} {x y : R_159} (hx : x ∈ M159 T) (hy : y ∈ M159 T) :
    x * y ∈ M159 T := by
  have h : M159 T * M159 T ≤ M159 T := by
    rw [M159, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro w ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] at hs ht
    change E159 s * E159 t ∈ M159 T
    by_cases hd : Disjoint s t
    · obtain ⟨c, _, hcm⟩ := E159_mul_of_disjoint hd
      rw [hcm]
      exact Submodule.smul_mem _ _ (E159_mem_M159 (Finset.union_subset hs ht))
    · rw [E159_mul_of_not_disjoint hd]; exact Submodule.zero_mem _
  exact h (Submodule.mul_mem_mul hx hy)

instance (T : Finset ℕ) : FiniteDimensional ℚ (M159 T) :=
  FiniteDimensional.span_of_finite ℚ ((T.powerset.finite_toSet).image _)

theorem repr_E159 (s : Finset ℕ) : basis159.repr (E159 s) = Finsupp.single s 1 := by
  rw [← basis159_apply, Module.Basis.repr_self]

/-- **Nondegeneracy of the top pairing.** -/
theorem exists_top_mul_ne_zero_159 {T : Finset ℕ} {w : R_159} (hw : w ∈ M159 T) (h0 : w ≠ 0) :
    ∃ m ∈ M159 T, basis159.repr (w * m) T ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ : (basis159.repr w).support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, Finsupp.support_eq_empty]
    intro h; exact h0 (by simpa using congrArg basis159.repr.symm h)
  have hsT : s ⊆ T := mem_M159_iff.mp hw s hs
  set u := T \ s with hu
  refine ⟨E159 u, E159_mem_M159 Finset.sdiff_subset, ?_⟩
  have hexp : basis159.repr (w * E159 u) T
      = ∑ s' ∈ (basis159.repr w).support,
          basis159.repr w s' * basis159.repr (E159 s' * E159 u) T := by
    conv_lhs => rw [← basis159_sum_repr w]
    rw [Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hds : Disjoint s u := Finset.disjoint_sdiff
  obtain ⟨c, hc, hcm⟩ := E159_mul_of_disjoint hds
  have hsu : s ∪ u = T := Finset.union_sdiff_of_subset hsT
  rw [hexp, Finset.sum_eq_single s]
  · rw [hcm, hsu, map_smul, repr_E159]
    simp [hc, Finsupp.mem_support_iff.mp hs]
  · intro s' hs' hne
    have hs'T : s' ⊆ T := mem_M159_iff.mp hw s' hs'
    by_cases hd : Disjoint s' u
    · obtain ⟨d, _, hdm⟩ := E159_mul_of_disjoint hd
      have hneT : s' ∪ u ≠ T := by
        intro heq
        apply hne
        ext i
        constructor
        · intro hi
          by_contra his
          have hiu : i ∈ u := by rw [hu, Finset.mem_sdiff]; exact ⟨hs'T hi, his⟩
          exact Finset.disjoint_left.mp hd hi hiu
        · intro hi
          have hiT : i ∈ T := hsT hi
          rw [← heq, Finset.mem_union] at hiT
          rcases hiT with h | h
          · exact h
          · rw [hu, Finset.mem_sdiff] at h; exact absurd hi h.2
      rw [hdm, map_smul, repr_E159]
      simp [hneT]
    · rw [E159_mul_of_not_disjoint hd]; simp
  · intro h; exact absurd hs h

/-- The top pairing on `M159 T`, as a map into the dual. -/
noncomputable def topPair159 (T : Finset ℕ) : M159 T →ₗ[ℚ] Module.Dual ℚ (M159 T) :=
  LinearMap.mk₂ ℚ (fun x m : M159 T => basis159.repr ((x : R_159) * m) T)
    (fun x y m => by simp [add_mul])
    (fun c x m => by simp)
    (fun x m n => by simp [mul_add])
    (fun c x m => by simp)

theorem topPair159_apply (T : Finset ℕ) (x m : M159 T) :
    topPair159 T x m = basis159.repr ((x : R_159) * m) T := rfl

theorem topPair159_surjective (T : Finset ℕ) : Function.Surjective (topPair159 T) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq).symm).mp ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  have hne' : (x : R_159) ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨m, hm, hmT⟩ := exists_top_mul_ne_zero_159 x.property hne'
  apply hmT
  have := LinearMap.congr_fun hx ⟨m, hm⟩
  rwa [topPair159_apply, LinearMap.zero_apply] at this

/-- **Double annihilator property of `⋀(V)`**: if every `r` with `r a = 0` also kills `y`,
then `y ∈ a ⋀(V)`. -/
theorem exists_eq_mul_of_lAnn_159 {a y : R_159} (h : ∀ r : R_159, r * a = 0 → r * y = 0) :
    ∃ c : R_159, y = a * c := by
  classical
  set T := (basis159.repr a).support.sup id ∪ (basis159.repr y).support.sup id
  have ha : a ∈ M159 T := M159_mono Finset.subset_union_left (mem_M159_sup a)
  have hy : y ∈ M159 T := M159_mono Finset.subset_union_right (mem_M159_sup y)
  by_contra hne
  push Not at hne
  let L : M159 T →ₗ[ℚ] M159 T :=
    (LinearMap.mulLeft ℚ a).restrict (fun m hm => M159_mul ha hm)
  have hL : ∀ m : M159 T, (L m : R_159) = a * m := fun _ => rfl
  have hyN : (⟨y, hy⟩ : M159 T) ∉ LinearMap.range L := by
    rintro ⟨m, hm⟩
    exact hne m (by rw [← hL, hm])
  obtain ⟨φ, hφy, hφN⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hyN inferInstance
  obtain ⟨x, rfl⟩ := topPair159_surjective T φ
  have hφL : ∀ m : M159 T, topPair159 T x (L m) = 0 := by
    intro m
    have : topPair159 T x (L m) ∈ (LinearMap.range L).map (topPair159 T x) :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self L m)
    rwa [hφN, Submodule.mem_bot] at this
  have hxa : (x : R_159) * a = 0 := by
    by_contra hxa
    obtain ⟨m, hm, hmT⟩ :=
      exists_top_mul_ne_zero_159 (M159_mul x.property ha) hxa
    apply hmT
    have := hφL ⟨m, hm⟩
    rwa [topPair159_apply, hL, ← mul_assoc] at this
  apply hφy
  rw [topPair159_apply]
  simp [h _ hxa]

end DartLean
