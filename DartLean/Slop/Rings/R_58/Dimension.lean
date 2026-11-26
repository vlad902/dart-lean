module

public import DartLean.Slop.Rings.R_58.Properties
public import DartLean.Slop.Rings.R_58.Def
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.Rings.R_58.P_148

@[expose] public section

/-! # Dimensions of `RING_000058` (`R_15 / finite rank`) -/

namespace DartLean

/-- **Cardinality of `RING_000058`**: `𝔠`.  Upper bound: `R_58` is a quotient of `R_15`, of
cardinality `𝔠`; lower bound: the `𝔠` many pairwise orthogonal nonzero idempotents `R_58.Max.e`
(indexed by `ℕ → Bool`) are pairwise distinct. -/
@[dart_ring_fact]
theorem R_58_card_eq : Cardinal.mk R_58 = Cardinal.continuum := by
  refine le_antisymm
    ((Cardinal.mk_le_of_surjective R_58.mk_surjective).trans R_15_card_eq.le) ?_
  have hinj : Function.Injective R_58.Max.e := by
    intro x y hxy
    by_contra hne
    have h1 := R_58.Max.orthogonalIdempotents_e.idem x
    have h2 := R_58.Max.orthogonalIdempotents_e.ortho hne
    have h3 : R_58.Max.e x * R_58.Max.e y = 0 := h2
    rw [← hxy] at h3
    exact R_58.Max.e_ne_zero x (by rw [← h1.eq]; exact h3)
  have := Cardinal.mk_le_of_injective hinj
  rwa [show Cardinal.mk (ℕ → Bool) = Cardinal.continuum by simp] at this

end DartLean
