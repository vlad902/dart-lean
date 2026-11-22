module

public import DartLean.Slop.Rings.R_137.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

section
/-- The maximal ideal of `R_137` is `(x)`. -/
@[dart_ring_fact]
theorem R_137_maximalIdeal_eq (prm : R_137.Param.{u}) :
    IsLocalRing.maximalIdeal (R_137 prm) = Ideal.span {R_137.X prm} :=
  maximalIdeal_eq_span_subX
end

/-- **The Jacobson radical of `RING_000137`** (a DVR with uniformizer `x`) is its maximal ideal
`(x)`. -/
@[dart_ring_fact]
theorem R_137_jacobson_eq (prm : R_137.Param.{u}) :
    Ring.jacobson (R_137 prm) = Ideal.span {R_137.X prm} :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal (R_137 prm)).trans (R_137_maximalIdeal_eq prm)

/-- `R_137` is a DVR with uniformizer `x`: its units are the elements outside `(x)`. -/
theorem R_137_mem_units_iff (prm : R_137.Param.{u}) (a : R_137 prm) :
    a ∈ units (R_137 prm) ↔ a ∉ Ideal.span {R_137.X prm} := by
  rw [mem_units_iff_notMem_jacobson_of_isLocalRing, R_137_jacobson_eq]

/-- `units (R_137 prm)` as a set (`R_137_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_137_units_eq (prm : R_137.Param.{u}) :
    (units (R_137 prm) : Set (R_137 prm)) = {a : R_137 prm | a ∉ Ideal.span {R_137.X prm}} :=
  Set.ext fun y => R_137_mem_units_iff (a := y)

end DartLean
