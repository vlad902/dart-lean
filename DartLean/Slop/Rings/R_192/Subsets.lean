module

public import DartLean.Slop.Rings.R_192.Properties
public import DartLean.Slop.QuasiFrobenius.FrobeniusLocal
public import DartLean.Ring
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- DART's recorded subset `Zero divisors = {0}`. -/
@[dart_ring_fact]
theorem R_192_zeroDivisors_eq : zeroDivisors R_192 = {0} := by
  ext r
  exact (not_congr (mem_nonZeroDivisors_iff_ne_zero (M₀ := R_192))).trans not_not

/-- DART's recorded subset `Idempotents = {0, 1}`. -/
@[dart_ring_fact]
theorem R_192_idempotents_eq : idempotents R_192 = {0, 1} := by
  ext r
  exact IsIdempotentElem.iff_eq_zero_or_one (G₀ := R_192)

/-- DART's recorded subset `Nilpotents = {0}`. -/
@[dart_ring_fact]
theorem R_192_nilpotents_eq : nilpotents R_192 = {0} := by
  ext r
  exact isNilpotent_iff_eq_zero (R := R_192)

/-- An element of the Magnus algebra is a unit iff its constant term is nonzero. -/
theorem R_192_isUnit_iff (x : R_192) : IsUnit x ↔ R_192Aug x ≠ 0 := by
  constructor
  · intro h
    exact (h.map R_192Aug).ne_zero
  · intro h
    refine R_192.isUnit_of_coeff_one_ne_zero fun h0 => h ?_
    simp [R_192Aug, h0]

/-- **The Jacobson radical of the Magnus algebra** `ℚ⟪X, Y⟫` is its maximal ideal `(X, Y)`: the
elements with zero constant term. -/
theorem R_192_mem_jacobson_iff (x : R_192) : x ∈ Ring.jacobson R_192 ↔ R_192Aug x = 0 := by
  rw [IsLocalRing.jacobson_eq_nonunitsIdeal, IsLocalRing.mem_nonunitsIdeal, R_192_isUnit_iff,
    not_not]

/-- `Ring.jacobson R_192` as a set (`R_192_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_192_jacobson_eq :
    (Ring.jacobson R_192 : Set R_192) = {x : R_192 | R_192Aug x = 0} :=
  Set.ext fun y => R_192_mem_jacobson_iff (x := y)

/-- **The unique maximal (left) ideal** of the local Magnus algebra is the ideal of nonunits,
the elements with zero constant term. -/
theorem R_192_mem_maximalIdeal_iff (x : R_192) :
    x ∈ IsLocalRing.nonunitsIdeal R_192 ↔ R_192Aug x = 0 := by
  rw [IsLocalRing.mem_nonunitsIdeal, R_192_isUnit_iff, not_not]

@[dart_ring_fact]
theorem R_192_maximalIdeal_eq :
    (IsLocalRing.nonunitsIdeal R_192 : Set (R_192)) = {x | R_192Aug x = 0} :=
  Set.ext (R_192_mem_maximalIdeal_iff)

theorem R_192_mem_units_iff (x : R_192) : x ∈ units R_192 ↔ R_192Aug x ≠ 0 :=
  R_192_isUnit_iff x

/-- `units R_192` as a set (`R_192_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_192_units_eq :
    (units R_192 : Set R_192) = {x : R_192 | R_192Aug x ≠ 0} :=
  Set.ext fun y => R_192_mem_units_iff (x := y)

end DartLean
