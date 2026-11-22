module

public import DartLean.Slop.Rings.R_99.Dimension
public import DartLean.Ring

@[expose] public section

namespace DartLean

universe u

/-- The units of the valuation ring are the elements of valuation `0`. -/
theorem R_99_mem_units_iff (prm : R_99.Param.{u}) (a : R_99 prm) :
    a ∈ units (R_99 prm) ↔ prm.v ((show addValuationRing prm.v from a : addValuationRing prm.v) : prm.K) = 0 :=
  (R_99.Dim.val_eq_zero_iff_isUnit prm.v a).symm

/-- `units (R_99 prm)` as a set (`R_99_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_99_units_eq (prm : R_99.Param.{u}) :
    (units (R_99 prm) : Set (R_99 prm)) =
      {a : R_99 prm | prm.v ((show addValuationRing prm.v from a : addValuationRing prm.v) : prm.K)
        = 0} :=
  Set.ext fun y => R_99_mem_units_iff (a := y)

/-- `RING_000099` is a valuation domain, hence local. -/
instance R_99_isLocalRing (prm : R_99.Param.{u}) : IsLocalRing (R_99 prm) :=
  have : PreValuationRing (addValuationRing prm.v) := preValuationRing_addValuationRing prm.v
  inferInstanceAs (IsLocalRing (addValuationRing prm.v))

/-- **The maximal ideal** of the valuation domain `RING_000099`: the elements of positive
valuation. -/
theorem R_99_mem_maximalIdeal_iff (prm : R_99.Param.{u}) (a : R_99 prm) :
    a ∈ IsLocalRing.maximalIdeal (R_99 prm) ↔
      0 < prm.v ((show addValuationRing prm.v from a : addValuationRing prm.v) : prm.K) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have h0 : (0 : WithTop (Lex (Fin prm.n → ℤ))) ≤
      prm.v ((show addValuationRing prm.v from a : addValuationRing prm.v) : prm.K) := a.property
  rw [← R_99.Dim.val_eq_zero_iff_isUnit prm.v a, h0.lt_iff_ne']

/-- `IsLocalRing.maximalIdeal (R_99 prm)` as a set (`R_99_mem_maximalIdeal_iff`). -/
@[dart_ring_fact]
theorem R_99_maximalIdeal_eq (prm : R_99.Param.{u}) :
    (IsLocalRing.maximalIdeal (R_99 prm) : Set (R_99 prm)) =
      {a : R_99 prm | 0 < prm.v
        ((show addValuationRing prm.v from a : addValuationRing prm.v) : prm.K)} :=
  Set.ext fun y => R_99_mem_maximalIdeal_iff (a := y)

/-- **The Jacobson radical** of `RING_000099` is its maximal ideal: the elements of positive
valuation. -/
theorem R_99_mem_jacobson_iff (prm : R_99.Param.{u}) (a : R_99 prm) :
    a ∈ Ring.jacobson (R_99 prm) ↔
      0 < prm.v ((show addValuationRing prm.v from a : addValuationRing prm.v) : prm.K) := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact R_99_mem_maximalIdeal_iff prm a

/-- `Ring.jacobson (R_99 prm)` as a set (`R_99_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_99_jacobson_eq (prm : R_99.Param.{u}) :
    (Ring.jacobson (R_99 prm) : Set (R_99 prm)) =
      {a : R_99 prm | 0 < prm.v
        ((show addValuationRing prm.v from a : addValuationRing prm.v) : prm.K)} :=
  Set.ext fun y => R_99_mem_jacobson_iff (a := y)

end DartLean
