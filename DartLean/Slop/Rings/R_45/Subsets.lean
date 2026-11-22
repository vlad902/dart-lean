module

public import DartLean.Slop.Rings.R_45.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

universe u

/-- The units of `k[x, x⁻¹; σ]` are the monomials `a xᵐ`, `a ≠ 0`. -/
theorem R_45_mem_units_iff (prm : R_45.Param.{u}) (f : R_45 prm) :
    f ∈ units (R_45 prm) ↔
      ∃ (m : ℤ) (a : prm.k), a ≠ 0 ∧ f = SkewMonoidAlgebra.single (Multiplicative.ofAdd m) a :=
  SkewLaurent.isUnit_iff_exists_single (k := prm.k) (f := f)

/-- `units (R_45 prm)` as a set (`R_45_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_45_units_eq (prm : R_45.Param.{u}) :
    (units (R_45 prm) : Set (R_45 prm)) =
      {f : R_45 prm | ∃ (m : ℤ) (a : prm.k), a ≠ 0 ∧ f = SkewMonoidAlgebra.single
        (Multiplicative.ofAdd m) a} :=
  Set.ext fun y => R_45_mem_units_iff (f := y)

end DartLean
