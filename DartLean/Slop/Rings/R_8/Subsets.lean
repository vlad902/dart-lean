module

public import DartLean.Slop.Rings.R_8.Def
public import Mathlib.RingTheory.Jacobson.Radical
public import DartLean.Ring
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-- **`SUBSET_000010` for `RING_000008`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_8_maximalIdeal_eq (prm : R_8.Param) : IsLocalRing.maximalIdeal (R_8 prm) = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
