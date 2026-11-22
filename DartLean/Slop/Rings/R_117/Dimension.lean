module

public import DartLean.Slop.Rings.R_117.Def
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_117_card_eq : Cardinal.mk R_117 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 R_117

end DartLean
