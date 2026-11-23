module

public import DartLean.Slop.Rings.R_5.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.PI.PIModuleFinite
public import DartLean.RingProperties.P_2.Def
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # `R_5`: ring-property facts

Proofs of `P_m` facts about `R_5` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000051` (polynomial identity) holds for `RING_000005`** (Hamilton's quaternions `ℍ`),
DART's `has_on_left = true` (a symmetric property).

DART's reason cites Kaplansky and guesses the identity `z(xy-yx)^2 = (xy-yx)^2 z`.  Nothing that
specific is needed: `ℍ` is `4`-dimensional over its centre `ℝ`, and a ring that is module-finite
over a central commutative subring satisfies the standard identity `s_{k+1}` for `k` the size of a
generating set (`P51.P_51_of_moduleFinite`, i.e. `P51.P_51_of_span`). -/
@[dart_ring_property]
theorem P_51_R_5 : P_51 R_5 := P51.P_51_of_moduleFinite ℝ (Quaternion ℝ)

end

section

@[dart_ring_property]
theorem P_163_R_5 : P_163 R_5 := by
  dsimp [P_163, R_5]
  exact ⟨inferInstance⟩

end

/-- **`PROP_000002` (division ring) for `RING_000005`**. -/
@[dart_ring_property]
theorem P_2_R_5 : P_2 R_5 :=
  ⟨inferInstance, fun _ h => isUnit_iff_ne_zero.mpr h⟩

end DartLean
