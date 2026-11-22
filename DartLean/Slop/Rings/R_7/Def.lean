module

public import DartLean.Attributes
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open Polynomial

namespace DartLean

@[implicit_reducible]
def R_7 := Polynomial ℚ

noncomputable instance : CommRing R_7 := inferInstanceAs (CommRing (Polynomial ℚ))

instance : Nontrivial R_7 := inferInstanceAs (Nontrivial (Polynomial ℚ))

attribute [dart_ring] R_7

end DartLean
