module

public import DartLean.Slop.Rings.R_5.Def
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_5_card_eq : Cardinal.mk R_5 = 𝔠 := by
  dsimp [R_5]
  rw [Cardinal.mk_congr (Quaternion.equivProd ℝ)]
  simp [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.continuum_mul_self]

end DartLean
