module

public import DartLean.Slop.Rings.R_129.Basic
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

section
open PowerSeries
/-- The maximal ideal of `R_129` is `(x)`. -/
@[dart_ring_fact]
theorem R_129_maximalIdeal_eq (prm : R_129.Param.{u}) :
    IsLocalRing.maximalIdeal (R_129 prm) = Ideal.span {R_129.X prm} :=
  maximalIdeal_eq_span_subX
end

/-- **The Jacobson radical of `RING_000129`** (a DVR with uniformizer `x`) is its maximal ideal
`(x)`. -/
@[dart_ring_fact]
theorem R_129_jacobson_eq (prm : R_129.Param.{u}) :
    Ring.jacobson (R_129 prm) = Ideal.span {R_129.X prm} :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal (R_129 prm)).trans (R_129_maximalIdeal_eq prm)

/-- `R_129` is local with maximal ideal `(X)`: its units are the elements outside `(X)`. -/
theorem R_129_mem_units_iff (prm : R_129.Param.{u}) (a : R_129 prm) :
    a ∈ units (R_129 prm) ↔ a ∉ Ideal.span {R_129.X prm} := by
  rw [mem_units_iff_notMem_jacobson_of_isLocalRing, R_129_jacobson_eq]

/-- `units (R_129 prm)` as a set (`R_129_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_129_units_eq (prm : R_129.Param.{u}) :
    (units (R_129 prm) : Set (R_129 prm)) = {a : R_129 prm | a ∉ Ideal.span {R_129.X prm}} :=
  Set.ext fun y => R_129_mem_units_iff (a := y)

end DartLean
