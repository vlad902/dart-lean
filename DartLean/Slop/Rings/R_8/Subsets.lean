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

/-- **DART's `SUBSET_000001`** (Jacobson radical) for `RING_000008`: `{0}`, `R_8` being a
field. -/
@[dart_ring_fact]
theorem R_8_jacobson_eq (prm : R_8.Param) : Ring.jacobson (R_8 prm) = ⊥ := by
  have := Ideal.bot_isMaximal (K := R_8 prm)
  exact le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le

/-- **DART's `SUBSET_000002`** (units) for `RING_000008`: everything but `0`. -/
@[dart_ring_fact]
theorem R_8_units_eq (prm : R_8.Param) : units (R_8 prm) = Set.univ \ {0} := by
  dsimp [units, R_8]
  ext x
  simp

/-- **DART's `SUBSET_000009`** (zero divisors) for `RING_000008`: `{0}`. -/
@[dart_ring_fact]
theorem R_8_zeroDivisors_eq (prm : R_8.Param) : zeroDivisors (R_8 prm) = {0} := by
  dsimp [R_8, zeroDivisors]
  simp

/-- **DART's `SUBSET_000004`** (idempotents) for `RING_000008`: `{0, 1}`. -/
@[dart_ring_fact]
theorem R_8_idempotents_eq (prm : R_8.Param) : idempotents (R_8 prm) = {0, 1} := by
  dsimp [R_8, idempotents]
  ext x
  simp [IsIdempotentElem.iff_eq_zero_or_one]

/-- **DART's `SUBSET_000003`** (nilpotents) for `RING_000008`: `{0}`. -/
@[dart_ring_fact]
theorem R_8_nilpotents_eq (prm : R_8.Param) : nilpotents (R_8 prm) = {0} := by
  dsimp [R_8, nilpotents]
  simp

/-- **`SUBSET_000010` for `RING_000008`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_8_maximalIdeal_eq (prm : R_8.Param) : IsLocalRing.maximalIdeal (R_8 prm) = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
