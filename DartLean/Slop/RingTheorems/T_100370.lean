module

public import DartLean.Slop.Localization.OreOfRegularUnits
public import DartLean.Slop.RingProperties.P_95.Def

@[expose] public section

namespace DartLean

/-! # `T_100370` — a left principally injective ring is left and right Ore

**Proof.** Every regular `s` is a unit (`isUnit_of_mem_nonZeroDivisors_of_P_95_left`): since
`s` has zero left annihilator, `r s ↦ r` is a well-defined map `R s → R`, and P-injectivity
extends it to an endomorphism of `ₗR`, i.e. right multiplication by some `c`. So `s c = 1`, and a
regular element with a one-sided inverse is a unit. Then `P_94_left_right_of_forall_isUnit`
applies.

The statement is exactly the entry. -/

variable {R : Type*} [Ring R]

/-- In a left P-injective ring every regular element is a unit. -/
theorem isUnit_of_mem_nonZeroDivisors_of_P_95_left (h : P_95.left R) {s : R}
    (hs : s ∈ nonZeroDivisors R) : IsUnit s := by
  let e := linearEquivSpanSingleton (mem_nonZeroDivisors_iff.mp hs).2
  obtain ⟨g, hg⟩ := h s e.symm.toLinearMap
  have hs1 : e.symm ⟨s, Ideal.subset_span rfl⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by simp [e])
  have hgs : g s = 1 := by
    rw [hg s (Ideal.subset_span rfl)]
    exact hs1
  have : s * g 1 = 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, hgs]
  exact isUnit_of_mul_eq_one_of_mem_nonZeroDivisors' hs this

@[dart_ring_theorem]
theorem T_100370 : P_95.left R → P_94.left R ∧ P_94.right R := fun h =>
  P_94_left_right_of_forall_isUnit fun _ hs => isUnit_of_mem_nonZeroDivisors_of_P_95_left h hs

end DartLean
