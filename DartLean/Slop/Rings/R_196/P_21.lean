module

public import DartLean.Slop.Rings.R_196.Basic
public import DartLean.Slop.RingProperties.P_21.Def

@[expose] public section

namespace DartLean

open R_196 TrivSqZeroExt

/-- `PROP_000021` for `RING_000196`: the Jacobson radical is nilpotent — it lies in `0 ⋉ D/W`
(`fst_eq_zero_of_mem_jacobson`), which squares to zero. -/
@[dart_ring_property]
theorem P_21_R_196 (prm : R_196.Param) : P_21 (R_196 prm) := by
  change IsNilpotent (Ring.jacobson (T prm))
  refine ⟨2, ?_⟩
  rw [Ideal.IsTwoSided.pow_succ, Submodule.pow_one, Submodule.zero_eq_bot, eq_bot_iff]
  refine Submodule.mul_le.mpr fun x hx y hy => ?_
  rw [Submodule.mem_bot]
  exact mul_eq_zero_of_fst (fst_eq_zero_of_mem_jacobson hx) (fst_eq_zero_of_mem_jacobson hy)

end DartLean
