module

public import DartLean.Slop.Rings.R_8.Def
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-- **DART's recorded cardinality `p` for `RING_000008`.** -/
@[dart_ring_fact]
theorem R_8_card_eq (prm : R_8.Param) : Cardinal.mk (R_8 prm) = prm.p := by
  rw [show (R_8 prm : Type) = ZMod prm.p from rfl, Cardinal.mk_fintype, ZMod.card]

end DartLean
