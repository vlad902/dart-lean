module

public import DartLean.Slop.Rings.R_162.Properties
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_162.RankCompletion
public import DartLean.Slop.Regular.RankFunctionUnits
public import DartLean.Slop.Regular.RankFunctionIdempotents
public import DartLean.Slop.Regular.RankFunctionNilpotent

@[expose] public section

namespace DartLean

/-- `R_162` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_162_zeroDivisors_eq (prm : R_162.Param) : zeroDivisors (R_162 prm) = (units (R_162 prm))ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr (P_14_R_162 prm)

/-- The rank function of `R_162 prm ≅ Ŝ` (`R_162.Param.hatEquiv`): the continuous extension
`N̂` of `x ↦ D (LP x)` from the AW\*-factor `S`, `D` its dimension function. -/
noncomputable def R_162.N (prm : R_162.Param) (x : R_162 prm) : ℝ :=
  prm.baerDimData.hatRank (prm.hatEquiv.symm x)

/-- **Units** of `R_162`: the elements of full rank, `N x = 1`
(`PseudoRankFunction.isUnit_iff_eq_one`). -/
theorem R_162_mem_units_iff (prm : R_162.Param) (x : R_162 prm) :
    x ∈ units (R_162 prm) ↔ R_162.N prm x = 1 := by
  change IsUnit x ↔ _
  rw [← isUnit_map_iff prm.hatEquiv.symm x]
  exact PseudoRankFunction.isUnit_iff_eq_one prm.baerDimData.isRankFunction_hatRankFunction
    prm.isVonNeumannRegular_hat _

/-- `units (R_162 prm)` as a set (`R_162_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_162_units_eq (prm : R_162.Param) :
    (units (R_162 prm) : Set (R_162 prm)) = {x : R_162 prm | R_162.N prm x = 1} :=
  Set.ext fun y => R_162_mem_units_iff (x := y)

/-- **Idempotents** of `R_162`: the `x` with `N x + N (1 - x) = 1`
(`PseudoRankFunction.isIdempotentElem_iff`). -/
theorem R_162_mem_idempotents_iff (prm : R_162.Param) (x : R_162 prm) :
    x ∈ idempotents (R_162 prm) ↔ R_162.N prm x + R_162.N prm (1 - x) = 1 := by
  change IsIdempotentElem x ↔ _
  have h : IsIdempotentElem x ↔ IsIdempotentElem (prm.hatEquiv.symm x) := by
    simp only [IsIdempotentElem, ← map_mul, EquivLike.apply_eq_iff_eq]
  rw [h, R_162.N, R_162.N, map_sub, map_one]
  exact PseudoRankFunction.isIdempotentElem_iff prm.baerDimData.isRankFunction_hatRankFunction
    prm.isVonNeumannRegular_hat _

/-- `idempotents (R_162 prm)` as a set (`R_162_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_162_idempotents_eq (prm : R_162.Param) :
    (idempotents (R_162 prm) : Set (R_162 prm)) =
      {x : R_162 prm | R_162.N prm x + R_162.N prm (1 - x) = 1} :=
  Set.ext fun y => R_162_mem_idempotents_iff (x := y)

/-- Truncation in the AW\*-factor: with `p = 1 - RP(a ^ m)`, `b = a * p` has `b ^ m = 0` and
`N̂ (a - b) = N (a RP(a ^ m)) ≤ D (RP (a ^ m)) = N (a ^ m)` (`LP ~ RP`). -/
theorem R_162.exists_pow_eq_zero_near (prm : R_162.Param) {m : ℕ} (hm : 0 < m) (a : prm.S) :
    ∃ b : prm.S, b ^ m = 0 ∧
      prm.baerDimData.hatRankFunction (prm.baerDimData.toHat a - prm.baerDimData.toHat b) ≤
        prm.baerDimData.hatRankFunction (prm.baerDimData.toHat a ^ m) := by
  set H := prm.baerDimData
  set e := H.rp (a ^ m)
  have he := H.isRP_rp (a ^ m)
  refine ⟨a * (1 - e), mul_pow_eq_zero_of_support hm ?_ ?_, ?_⟩
  · rw [mul_sub, mul_one, H.mul_rp, sub_self]
  · intro t ht
    rw [sub_mul, one_mul, he.2.2 t ht, sub_zero]
  · simp only [BaerStar.BaerDimData.hatRankFunction_apply, ← map_sub, ← map_pow,
      BaerStar.BaerDimData.hatRank_toHat]
    have hsub : a - a * (1 - e) = a * e := by noncomm_ring
    rw [hsub, H.rank_eq_D_rp (a ^ m), ← H.rank_proj (H.isStarProjection_rp _)]
    exact H.rank.mul_le_right _ _

/-- The image of `S` is dense in its rank completion `Ŝ`. -/
theorem R_162.exists_toHat_near (prm : R_162.Param) (x : prm.baerDimData.Hat) {ε : ℝ}
    (hε : 0 < ε) : ∃ a : prm.S,
      prm.baerDimData.hatRankFunction (x - prm.baerDimData.toHat a) < ε := by
  obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe
    (α := PseudoRankFunction.WithRank prm.baerDimData.rank)).exists_dist_lt x hε
  refine ⟨prm.baerDimData.ofW y, ?_⟩
  rwa [BaerStar.BaerDimData.coe_eq_toHat, BaerStar.BaerDimData.dist_eq_hatRank] at hy

/-- **Nilpotents** of `R_162`: `x` is nilpotent iff, for one fixed exponent `m > 0`, it is a
rank-metric limit of elements `a` of the AW\*-factor `S` with `a ^ m = 0`.  (Telescoping gives
`N (x ^ m - y ^ m) ≤ m N (x - y)`; conversely `a ∈ S` is truncated to `a (1 - RP(a ^ m))` at rank
cost `≤ N (a ^ m)`; `PseudoRankFunction.isNilpotent_iff_forall_near_of_trunc`.) -/
@[dart_ring_fact]
theorem R_162_nilpotents_eq (prm : R_162.Param) :
    nilpotents (R_162 prm) =
      {x | ∃ m : ℕ, 0 < m ∧ ∀ ε : ℝ, 0 < ε →
        ∃ a : prm.S, a ^ m = 0 ∧
          R_162.N prm (x - prm.hatEquiv (prm.baerDimData.toHat a)) < ε} := by
  ext x
  have key := prm.baerDimData.hatRankFunction.isNilpotent_iff_forall_near_of_trunc
    (S := fun _ : Unit ↦ prm.S) prm.baerDimData.isRankFunction_hatRankFunction
    (fun _ ↦ prm.baerDimData.toHat)
    (fun _ hm _ a ↦ R_162.exists_pow_eq_zero_near prm hm a)
    (fun x ε hε ↦ by
      obtain ⟨a, h⟩ := R_162.exists_toHat_near prm x hε
      exact ⟨(), a, h⟩) (prm.hatEquiv.symm x)
  have hnil : IsNilpotent x ↔ IsNilpotent (prm.hatEquiv.symm x) :=
    ⟨fun h ↦ h.map prm.hatEquiv.symm, fun h ↦ by
      simpa using h.map prm.hatEquiv⟩
  change IsNilpotent x ↔ _
  rw [hnil, key]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦
    ⟨fun ⟨_, a, ha, h⟩ ↦ ⟨a, ha, ?_⟩, fun ⟨a, ha, h⟩ ↦ ⟨(), a, ha, ?_⟩⟩
  · simpa [R_162.N, map_sub] using h
  · simpa [R_162.N, map_sub] using h

end DartLean
