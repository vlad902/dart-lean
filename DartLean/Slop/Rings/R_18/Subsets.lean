module

public import DartLean.Slop.Rings.R_18.Def
public import DartLean.Ring
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

open Cardinal

namespace DartLean


/-- **`SUBSET_000010` for `RING_000018`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_18_maximalIdeal_eq : IsLocalRing.maximalIdeal R_18 = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
