module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.AlgebraicCard
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-- The algebraic closure of `F₂ = ZMod 2`. -/
@[implicit_reducible]
noncomputable def R_106 := AlgebraicClosure (ZMod 2)

noncomputable instance : Field R_106 := by unfold R_106; infer_instance

/-- `AlgebraicClosure (ZMod 2)` is countable: every element is algebraic over the countable
field `ZMod 2` (`Algebra.IsAlgebraic.isAlgebraic`), and the set of algebraic elements of an
algebra over a countable domain is countable (`Algebraic.countable`). -/
theorem R_106_countable : Countable R_106 := by
  dsimp [R_106]
  have h : { x : AlgebraicClosure (ZMod 2) | IsAlgebraic (ZMod 2) x } = Set.univ := by
    ext x; simp [Algebra.IsAlgebraic.isAlgebraic x]
  have := Algebraic.countable (ZMod 2) (AlgebraicClosure (ZMod 2))
  rw [h, Set.countable_univ_iff] at this
  exact this

attribute [dart_ring] R_106

end DartLean
