module

public import DartLean.Slop.Rings.R_108.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

universe u

/-- The units of `k[x; D]` are the nonzero constants. -/
theorem R_108_mem_units_iff (prm : R_108.Param.{u}) (f : R_108 prm) :
    f ∈ units (R_108 prm) ↔ ∃ c : prm.k, c ≠ 0 ∧ f = DiffPoly.C prm.D c :=
  DiffPoly.isUnit_iff_eq_C (k := prm.k) (d := prm.D) (f := f)

/-- `units (R_108 prm)` as a set (`R_108_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_108_units_eq (prm : R_108.Param.{u}) :
    (units (R_108 prm) : Set (R_108 prm)) =
      {f : R_108 prm | ∃ c : prm.k, c ≠ 0 ∧ f = DiffPoly.C prm.D c} :=
  Set.ext fun y => R_108_mem_units_iff (f := y)

end DartLean
