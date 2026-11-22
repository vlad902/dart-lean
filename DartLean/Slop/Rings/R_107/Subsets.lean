module

public import DartLean.Slop.Rings.R_107.Def
public import DartLean.Ring
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient

@[expose] public section

open Cardinal Filter

namespace DartLean

@[dart_ring_fact]
theorem R_107_units_eq (prm : R_107.Param) : units (R_107 prm) = {x : R_107 prm | x ≠ 0} := by
  dsimp [units]
  ext x
  exact isUnit_iff_ne_zero

/-- **`SUBSET_000010` for `RING_000107`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_107_maximalIdeal_eq (prm : R_107.Param) : IsLocalRing.maximalIdeal (R_107 prm) = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
