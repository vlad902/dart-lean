module

public import DartLean.Slop.Rings.R_3.Def
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_3_card_eq : Cardinal.mk R_3 = 𝔠 := by
  dsimp [R_3]
  exact Cardinal.mk_real

end DartLean
