module

public import DartLean.Slop.Rings.R_133.Basis
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open Cardinal

namespace DartLean

namespace R_133

variable (prm : R_133.Param.{u})

/-- The generators `x ↦ gE x` are pairwise distinct: `gS x · gE x = 1`, `gS x · gE y = 0`. -/
theorem gE_injective : Function.Injective (gE prm) := fun x y h => by
  by_contra hxy
  have h1 := gS_mul_gE_self prm x
  rw [h, gS_mul_gE_of_ne prm hxy] at h1
  exact zero_ne_one h1

/-- `#W ≤ #X` for the free monoid with zero `W` on `X ⊔ X`. -/
theorem mk_W_le : #(W prm) ≤ #prm.X := by
  have hX : ℵ₀ ≤ #prm.X := aleph0_le_mk _
  change #(Option (FreeMonoid (prm.X ⊕ prm.X))) ≤ _
  rw [mk_option, mk_congr FreeMonoid.toListEquiv, mk_list_eq_max_mk_aleph0, mk_sum, lift_id, add_eq_self hX,
    max_eq_left hX, add_one_eq hX]

end R_133

/-- **`RING_000133` has cardinality `max #X #K`** (`DIM_000003`).  `R_133` is a quotient of
`K[M]`, `M` a quotient of the free monoid with zero on `X ⊔ X*`, so `#R_133 ≤ max #K #X`
(`X` infinite); conversely `K` embeds, and so does `X` through the pairwise distinct generators
`gE x`. -/
@[dart_ring_fact]
theorem R_133_card_eq (prm : R_133.Param.{u}) :
    Cardinal.mk (R_133 prm) = max (#prm.X) (#prm.K) := by
  have hM : Infinite (R_133.Mon prm) :=
    Infinite.of_injective (fun x => R_133.mk prm (R_133.gen prm x))
      fun x y hxy => R_133.gE_injective prm (congrArg (R_133.ofM prm) hxy)
  refine le_antisymm ?_ (max_le (mk_le_of_injective (R_133.gE_injective prm))
    (mk_le_of_injective (algebraMap prm.K (R_133 prm)).injective))
  refine (mk_le_of_surjective (R_133.proj_surjective prm)).trans ?_
  rw [MonoidAlgebra.cardinalMk_of_infinite, max_comm]
  exact max_le_max ((mk_le_of_surjective (R_133.mk_surjective prm)).trans (R_133.mk_W_le prm))
    le_rfl

end DartLean
