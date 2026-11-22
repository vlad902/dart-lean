module

public import DartLean.Slop.Rings.R_62.Def
public import DartLean.Slop.Rings.R_62.Subsets
public import DartLean.Slop.Rings.R_62.Properties
public import DartLean.Slop.Socle.LoewyLocal
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

universe u

/-- **`#R_62 = ℵ₀`** (DART `DIM_000003`).  `R_62 = T(ℚ, V)` is `ℚ × V` as a set, and `V` is
countable (`dim V = ℵ₀` over the countable field `ℚ`) and infinite (it is not finite
dimensional). -/
@[dart_ring_fact]
theorem R_62_card_eq (prm : R_62.Param.{u}) : Cardinal.mk (R_62 prm) = Cardinal.aleph0 := by
  have hinf : Infinite prm.V := not_finite_iff_infinite.mp fun hf =>
    prm.not_finiteDimensional (Module.Finite.of_finite)
  have : Infinite (R_62 prm) := inferInstanceAs (Infinite (ℚ × prm.V))
  have : Countable (R_62 prm) := inferInstanceAs (Countable (ℚ × prm.V))
  exact Cardinal.mk_eq_aleph0 _

/-- **`RING_000062` has Loewy length `2`** (`DIM_000007`, left; the ring is commutative so this is
also the right cell): it is local with `J = {x | x.fst = 0}`, `J² = 0` and `J ≠ 0`. -/
@[dart_ring_fact]
theorem R_62_loewyLength_eq (prm : R_62.Param.{u}) : loewyLengthLeft (R_62 prm) = 2 := by
  have : IsLocalRing (R_62 prm) := P_23_R_62 prm
  have hJ : ∀ x : R_62 prm, x ∈ Ring.jacobson (R_62 prm) ↔ TrivSqZeroExt.fst x = 0 := fun x =>
    Set.ext_iff.mp (R_62_jacobson_eq prm) x
  refine loewyLengthLeft_eq_two_of_isLocalRing ?_ ?_
  · rw [jacobson_sq_eq_mul, eq_bot_iff, Submodule.mul_le]
    intro a ha b hb
    rw [Ideal.mem_bot]
    exact R_62_mul_eq_zero_of_fst prm ((hJ a).mp ha) ((hJ b).mp hb)
  · intro h
    obtain ⟨w, hw⟩ := R_62_exists_ne_zero prm
    have hmem : (TrivSqZeroExt.inr w : R_62 prm) ∈ Ring.jacobson (R_62 prm) := by
      rw [hJ]; simp
    rw [h, Ideal.mem_bot] at hmem
    exact hw (by simpa using congrArg TrivSqZeroExt.snd hmem)

end DartLean
