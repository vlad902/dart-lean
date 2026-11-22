module

public import Mathlib.Algebra.Quaternion
public import DartLean.Attributes
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

open Quaternion

namespace DartLean

/-- `ℍ[ℚ]`, Hamilton's classical (rational) quaternions. -/
@[implicit_reducible]
def R_180 := Quaternion ℚ

/-- `ℍ[R]` is a `DivisionRing` for any `[LinearOrder R] [IsStrictOrderedRing R] [Field R]`
(`Quaternion.instDivisionRing`); `ℚ` is a `LinearOrderedField`, so this is immediate. -/
instance : DivisionRing R_180 := by unfold R_180; infer_instance

-- No `cardinality` dimension is recorded by DART for `RING_000180`, so no `R_180_card_eq` is
-- added. `ringKrullDim` needs `[CommSemiring R]`: `ℍ[ℚ]` is genuinely noncommutative
-- (`i * j = k ≠ -k = j * i`, see `not_P_1_R_180`), so it has no such instance and this dimension
-- fact (DART records `0`, as expected for a division ring) is not statable here.

attribute [dart_ring] R_180

end DartLean
