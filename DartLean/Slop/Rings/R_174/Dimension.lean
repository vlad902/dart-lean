module

public import DartLean.Slop.Rings.R_174.Def
public import DartLean.Slop.Endomorphism.EndFinsuppCard
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_174.Properties
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- **`#R_174 = 𝔠`** (DART `DIM_000003`): `RCFM_ω(ℚ)` sits in `End_ℚ(ℕ →₀ ℚ)` (of cardinality `𝔠`)
and contains all diagonal matrices. -/
@[dart_ring_fact]
theorem R_174_card_eq : Cardinal.mk R_174 = Cardinal.continuum := by
  refine EndFinsupp.mk_eq_continuum_of_diagMap R_174.toEnd R_174.toEnd_injective fun g => ?_
  refine ⟨⟨EndFinsupp.diagMap g, ?_⟩, rfl⟩
  intro i
  refine Set.Finite.subset (Set.finite_singleton i) fun j hj => ?_
  by_contra hne
  exact hj (by rw [EndFinsupp.entry_diagMap]; exact Finsupp.single_eq_of_ne' (by simpa using hne))

/-- **DART's `DIM_000001` for `RING_000174`: `1`.**  `RCFM_ω(ℚ)` is fully prime (`P_17_R_174`)
and its only nonzero proper ideal is `FM`: a nonzero ideal contains every finite-rank element
(`ScalarFR.mem_of_fg`), and an element outside `FM` has `p x q = 1`
(`R_174.exists_mul_mul_eq_one`).  So the primes are `0 ⊊ FM`. -/
@[dart_ring_fact]
theorem R_174_krullDim_eq : ringClassicalKrullDim R_174 = 1 := by
  have : Nontrivial R_174 := by unfold R_174; infer_instance
  refine ringClassicalKrullDim_eq_one_of_P_17 P_17_R_174 R_174FMIdeal R_174FMIdeal_ne_bot
    R_174FMIdeal_ne_top fun I hI0 hIt => ?_
  obtain ⟨z, hzI, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
    by_contra! h
    exact hI0 (eq_bot_iff.mpr fun x hx => (h x hx : x = 0))
  let φ : R_174 →ₐ[ℚ] Module.End ℚ (ℕ →₀ ℚ) := R_174Sub.val
  have hFM : R_174FMIdeal ≤ I := fun y hy =>
    ScalarFR.mem_of_fg φ Subtype.val_injective
      (fun i w => ⟨⟨_, rankOne_mem_R_174Sub i w⟩, rfl⟩) I hzI hz0
      (mem_R_58S.mp (R_173FM_subset_R_58S (mem_R_174FMIdeal.mp hy)))
  refine le_antisymm (fun x hx => ?_) hFM
  by_contra hxF
  obtain ⟨p, q, hpq⟩ := R_174.exists_mul_mul_eq_one hxF
  refine hIt ((TwoSidedIdeal.one_mem_iff I).mp ?_)
  rw [← hpq]
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hx)

end DartLean
