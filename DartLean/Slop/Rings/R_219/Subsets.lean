module

public import DartLean.Slop.Rings.R_219.Def
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

namespace DartLean

/-- **`SUBSET_000010` for `RING_000219`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_219_maximalIdeal_eq : IsLocalRing.maximalIdeal R_219 = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
