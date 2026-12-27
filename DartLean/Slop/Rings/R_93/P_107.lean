module

public import DartLean.Slop.Rings.R_93.ScalarFR
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Endomorphism.ScalarPlusFiniteRank

@[expose] public section

namespace DartLean

open Module (Dual)

/-! # `PROP_000107` (simple-injective) fails on the left for `RING_000093`

`R = ℚ·1 + S ⊆ End_ℚ(V)`, `S` the finite-rank maps.  Take the left ideal `T = S` and a functional
`ξ ∈ V**` that is not an evaluation (`R_93.exists_notMem_range_eval`).  For `x ∈ S` let `Φ x ∈ V`
be the vector with `ψ (Φ x) = ξ (ψ ∘ x)` for all `ψ ∈ V*` (it exists because `x` is a finite sum
of rank-one maps `ψₖ ⊗ wₖ`: `Φ x = ∑ ξ(ψₖ) wₖ`).  Then `f : x ↦ (Φ x) ⊗ e₀*` is left linear with
image the minimal left ideal `R·E₀₀`.  An extension would be right multiplication by some `c`,
and comparing at `x = e₀ ⊗ ψ` gives `ξ ψ = ψ (c e₀)` for all `ψ`, i.e. `ξ = ev_{c e₀}`. -/

namespace R_93

/-! ## `V ≠ V**`: a functional on `V*` killing all the coordinate functionals -/

/-- The `ℚ`-subspace of `V* = Dual ℚ V` of functionals with finitely many nonzero coordinates. -/
def coordFinite : Submodule ℚ (Dual ℚ (ℕ →₀ ℚ)) where
  carrier := {φ | {n : ℕ | φ (Finsupp.single n 1) ≠ 0}.Finite}
  add_mem' {φ ψ} hφ hψ := (hφ.union hψ).subset (by
    intro n hn
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Classical.not_not] at hc
    exact hn (by simp [hc.1, hc.2]))
  zero_mem' := by simp [Set.ofPred_false]
  smul_mem' c φ hφ := hφ.subset (by
    intro n hn
    simp only [Set.mem_ofPred_eq, LinearMap.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero,
      not_or] at hn
    exact hn.2)

theorem lapply_mem_coordFinite (n : ℕ) :
    (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) n : Dual ℚ (ℕ →₀ ℚ)) ∈ coordFinite := by
  refine Set.Finite.subset (Set.finite_singleton n) fun m hm => ?_
  simp only [Set.mem_ofPred_eq, FunLike.evalLinearMap_apply, Finsupp.single_apply, ne_eq,
    ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not] at hm
  simpa using hm.symm

/-- The "sum of all coordinates" functional is not in `coordFinite`. -/
theorem coordFinite_lt_top : coordFinite < ⊤ := by
  refine lt_of_le_of_ne le_top fun h => ?_
  set σ : Dual ℚ (ℕ →₀ ℚ) := Finsupp.linearCombination ℚ (fun _ : ℕ => (1 : ℚ)) with hσ
  have hmem : σ ∈ coordFinite := h ▸ Submodule.mem_top
  refine Set.infinite_univ (α := ℕ) (hmem.subset ?_)
  intro n _
  simp [hσ]

/-- A nonzero element of `V**` that is **not** in the image of `V`: any nonzero functional on
`V*` killing `coordFinite` (in particular killing every coordinate functional). -/
theorem exists_notMem_range_eval :
    ∃ ξ : Dual ℚ (Dual ℚ (ℕ →₀ ℚ)),
      ξ ≠ 0 ∧ ∀ v : ℕ →₀ ℚ, Module.Dual.eval ℚ (ℕ →₀ ℚ) v ≠ ξ := by
  obtain ⟨ξ, hξ0, hξ⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top coordFinite_lt_top inferInstance
  refine ⟨ξ, hξ0, fun v hv => hξ0 ?_⟩
  have hv0 : v = 0 := by
    ext n
    have : ξ (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) n : Dual ℚ (ℕ →₀ ℚ)) = 0 := by
      have hmem : ξ (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) n : Dual ℚ (ℕ →₀ ℚ)) ∈ coordFinite.map ξ :=
        Submodule.mem_map_of_mem (lapply_mem_coordFinite n)
      rw [hξ] at hmem
      simpa using hmem
    rw [← hv] at this
    simpa using this
  rw [← hv, hv0, map_zero]

/-- The finite-rank elements, as a left ideal. -/
noncomputable def socIdeal : Ideal R_93 where
  carrier := {x | R_93.toEnd x ∈ R_58S}
  add_mem' {x y} hx hy := by
    change R_93.toEnd (x + y) ∈ R_58S
    rw [map_add]
    exact R_58S.add_mem hx hy
  zero_mem' := by
    change R_93.toEnd 0 ∈ R_58S
    rw [map_zero]
    exact R_58S.zero_mem
  smul_mem' c {x} hx := by
    change R_93.toEnd (c * x) ∈ R_58S
    rw [map_mul]
    exact R_58S.mul_mem_left _ _ hx

theorem rankOneElt_mem_socIdeal (ψ : Dual ℚ (ℕ →₀ ℚ)) (w : ℕ →₀ ℚ) :
    rankOneElt ψ w ∈ socIdeal :=
  mem_R_58S.mpr ((Submodule.fg_span_singleton w).of_le (by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨ψ x, rfl⟩))

theorem eq_zero_of_forall_dual {v : ℕ →₀ ℚ} (h : ∀ ψ : Dual ℚ (ℕ →₀ ℚ), ψ v = 0) : v = 0 :=
  Finsupp.ext fun n => by simpa using h (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) n)

/-- The vector `Φ x` with `ψ (Φ x) = ξ (ψ ∘ x)`. -/
theorem exists_rep (ξ : Dual ℚ (Dual ℚ (ℕ →₀ ℚ))) (x : socIdeal) :
    ∃ v : ℕ →₀ ℚ, ∀ ψ : Dual ℚ (ℕ →₀ ℚ), ψ v = ξ (ψ ∘ₗ R_93.toEnd x) := by
  obtain ⟨n, ψs, ws, hsum⟩ := exists_sum_rankOneElt x.property
  refine ⟨∑ i, ξ (ψs i) • ws i, fun ψ => ?_⟩
  have : ψ ∘ₗ R_93.toEnd x = ∑ i, ψ (ws i) • ψs i := by
    rw [hsum, map_sum]
    refine LinearMap.ext fun v => ?_
    simp [LinearMap.sum_apply, mul_comm]
  rw [this, map_sum, map_sum]
  simp [mul_comm]

/-- The representing vector. -/
noncomputable def rep (ξ : Dual ℚ (Dual ℚ (ℕ →₀ ℚ))) (x : socIdeal) : ℕ →₀ ℚ :=
  (exists_rep ξ x).choose

theorem rep_spec (ξ : Dual ℚ (Dual ℚ (ℕ →₀ ℚ))) (x : socIdeal) (ψ : Dual ℚ (ℕ →₀ ℚ)) :
    ψ (rep ξ x) = ξ (ψ ∘ₗ R_93.toEnd x) :=
  (exists_rep ξ x).choose_spec ψ

theorem rep_eq {ξ : Dual ℚ (Dual ℚ (ℕ →₀ ℚ))} {x : socIdeal} {v : ℕ →₀ ℚ}
    (h : ∀ ψ : Dual ℚ (ℕ →₀ ℚ), ψ v = ξ (ψ ∘ₗ R_93.toEnd x)) : rep ξ x = v := by
  refine sub_eq_zero.mp (eq_zero_of_forall_dual fun ψ => ?_)
  rw [map_sub, rep_spec, h, sub_self]

/-- The map `x ↦ (Φ x) ⊗ e₀*`. -/
noncomputable def repMap (ξ : Dual ℚ (Dual ℚ (ℕ →₀ ℚ))) : socIdeal →ₗ[R_93] R_93 where
  toFun x := rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 0) (rep ξ x)
  map_add' x y := by
    have : rep ξ (x + y) = rep ξ x + rep ξ y := rep_eq fun ψ => by
      rw [map_add, rep_spec, rep_spec, ← map_add]
      congr 1
      refine LinearMap.ext fun v => ?_
      simp
    refine R_93.toEnd_injective (LinearMap.ext fun v => ?_)
    simp [this, smul_add]
  map_smul' c x := by
    have : rep ξ (c • x) = R_93.toEnd c (rep ξ x) := rep_eq fun ψ => by
      rw [← LinearMap.comp_apply, rep_spec]
      congr 1
    refine R_93.toEnd_injective (LinearMap.ext fun v => ?_)
    simp [this, map_mul, mul_apply_eq_comp]

theorem toEnd_repMap (ξ : Dual ℚ (Dual ℚ (ℕ →₀ ℚ))) (x : socIdeal) :
    R_93.toEnd (repMap ξ x) = LinearMap.smulRight (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 0) (rep ξ x) := rfl

theorem lapply_comp_smulRight (ψ : Dual ℚ (ℕ →₀ ℚ)) :
    (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 0 : Dual ℚ (ℕ →₀ ℚ)) ∘ₗ LinearMap.smulRight ψ (Finsupp.single 0 1) = ψ :=
  LinearMap.ext fun v => by simp [FunLike.evalLinearMap_apply]

end R_93

open R_93 in
/-- **`RING_000093` is not left simple-injective** (DART `has_on_left = false`). -/
@[dart_ring_property]
theorem not_P_107_left_R_93 : ¬ P_107.left R_93 := by
  intro h
  obtain ⟨ξ, hξ0, hξ⟩ := exists_notMem_range_eval
  set E : R_93 := rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 0) (Finsupp.single 0 1)
  have hatom : IsAtom (Ideal.span ({E} : Set R_93)) :=
    ScalarFR.isAtom_span toEndAlg toEndAlg_injective toEndAlg_rankOne
      (Finsupp.single_ne_zero.mpr one_ne_zero) rfl
  have hle : LinearMap.range (repMap ξ) ≤ Ideal.span ({E} : Set R_93) := by
    rintro _ ⟨x, rfl⟩
    refine Ideal.mem_span_singleton'.mpr ⟨repMap ξ x, R_93.toEnd_injective ?_⟩
    refine LinearMap.ext fun v => ?_
    rw [map_mul, mul_apply_eq_comp, toEnd_repMap]
    simp [E]
  have hne : LinearMap.range (repMap ξ) ≠ ⊥ := by
    obtain ⟨ψ, hψ⟩ : ∃ ψ, ξ ψ ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hξ0 (LinearMap.ext hc)
    intro hbot
    have hmem : repMap ξ ⟨_, rankOneElt_mem_socIdeal ψ (Finsupp.single 0 1)⟩ = 0 := by
      have : repMap ξ ⟨_, rankOneElt_mem_socIdeal ψ (Finsupp.single 0 1)⟩ ∈
          LinearMap.range (repMap ξ) := ⟨_, rfl⟩
      rw [hbot] at this
      exact (Submodule.mem_bot _).mp this
    have h1 := congrArg (fun t => R_93.toEnd t (Finsupp.single 0 1) 0) hmem
    simp only [toEnd_repMap, LinearMap.smulRight_apply, map_zero, LinearMap.zero_apply,
      FunLike.coe_zero, Pi.zero_apply] at h1
    have h2 := rep_spec ξ ⟨_, rankOneElt_mem_socIdeal ψ (Finsupp.single 0 1)⟩
      (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 0)
    rw [toEnd_rankOneElt, lapply_comp_smulRight] at h2
    simp only [FunLike.evalLinearMap_apply, Finsupp.single_eq_same, one_smul] at h1 h2
    exact hψ (h2 ▸ h1)
  have hsimple : IsSimpleModule R_93 (LinearMap.range (repMap ξ)) := by
    rw [isSimpleModule_iff_isAtom]
    rcases hatom.le_iff.mp hle with h0 | h0
    · exact absurd h0 hne
    · rw [h0]; exact hatom
  obtain ⟨g, hg⟩ := h socIdeal (repMap ξ) hsimple
  set c := g 1
  refine hξ (R_93.toEnd c (Finsupp.single 0 1)) (LinearMap.ext fun ψ => ?_)
  have hx := rankOneElt_mem_socIdeal ψ (Finsupp.single 0 1)
  have h1 := hg _ hx
  have h2 : g (rankOneElt ψ (Finsupp.single 0 1)) = rankOneElt ψ (Finsupp.single 0 1) * c := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h2] at h1
  have h3 := congrArg (fun t => R_93.toEnd t (Finsupp.single 0 1) 0) h1
  simp only [map_mul, mul_apply_eq_comp, toEnd_repMap, toEnd_rankOneElt,
    LinearMap.smulRight_apply] at h3
  have h4 := rep_spec ξ ⟨_, hx⟩ (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 0)
  rw [toEnd_rankOneElt, lapply_comp_smulRight] at h4
  simp only [FunLike.evalLinearMap_apply, Finsupp.single_eq_same, one_smul, smul_apply,
    smul_eq_mul, mul_one] at h3 h4
  rw [Module.Dual.eval_apply, h3, h4]

end DartLean
