module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import DartLean.Attributes
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open Cardinal Filter Topology

namespace DartLean

/-- The 2-adic integers `ℤ_[2]`. -/
@[implicit_reducible]
noncomputable def R_84 := PadicInt 2

noncomputable instance : CommRing R_84 := by unfold R_84; infer_instance

instance : Nontrivial R_84 := inferInstanceAs (Nontrivial (PadicInt 2))

attribute [dart_ring] R_84

end DartLean
