module

public import Mathlib.Algebra.Field.ZMod
public import DartLean.Attributes
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open Cardinal

namespace DartLean

-- `RING_000057` is $\prod_{i=1}^\infty F_2$, the countable product of copies of the field with
-- two elements.
@[implicit_reducible]
def R_57 := (ℕ → ZMod 2)

instance : CommRing R_57 := by unfold R_57; infer_instance

instance : Nontrivial R_57 := by unfold R_57; infer_instance

-- Every coordinate of `ZMod 2` squares to itself, so `R_57` is a Boolean ring: this drives every
-- fact below (Krull dimension `0`, `Ring.jacobson = ⊥`, `nilpotents = {0}`).
theorem R_57_sq (x : R_57) : x * x = x := by
  have h2 : ∀ a : ZMod 2, a * a = a := by decide
  funext i
  exact h2 (x i)

attribute [dart_ring] R_57

end DartLean
