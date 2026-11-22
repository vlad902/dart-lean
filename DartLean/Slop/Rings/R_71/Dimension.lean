module

public import DartLean.Slop.Rings.R_71.Def
public import DartLean.Slop.Dimension.KrullDimZero
public import DartLean.Slop.Rings.R_71.P_64
public import DartLean.Slop.Rings.R_71.Subsets
public import DartLean.Slop.Dimension.NilpotentLocalWeakGlobalDim
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- **`RING_000071` has Loewy length `3`** (`DIM_000007`, left; the ring is commutative so this is
also the right cell): local with `J = (Xᵢ)`, `J³ = 0` and `m = x₀² ∈ J²` nonzero. -/
@[dart_ring_fact]
theorem R_71_loewyLength_eq : loewyLengthLeft R_71 = 3 := by
  refine loewyLengthLeft_eq_three_of_isLocalRing ?_ ?_
  · rw [R_71_jacobson_eq, ← Ideal.map_pow, eq_bot_iff]
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact M_71_pow_three_le_I_71 hw
  · intro h
    have hx : x71 0 ∈ Ring.jacobson R_71 := by
      rw [R_71_jacobson_eq]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨0, rfl⟩)
    have hm : m71 ∈ Ring.jacobson R_71 ^ 2 := Ideal.pow_mem_pow hx 2
    rw [h, Ideal.mem_bot] at hm
    exact R_71_m_ne_zero hm

end DartLean
