module

public import DartLean.Slop.Rings.R_109.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

universe u

/-- The units of Cozzens' `K[x, x⁻¹; σ]` are the monomials `a xᵐ`, `a ≠ 0`. -/
theorem R_109_mem_units_iff (f : R_109.{u}) :
    f ∈ units R_109.{u} ↔ ∃ (m : ℤ) (a : CozzensField.{u}), a ≠ 0 ∧
      f = SkewMonoidAlgebra.single (Multiplicative.ofAdd m) a :=
  SkewLaurent.isUnit_iff_exists_single (k := CozzensField.{u}) (f := f)

/-- `units R_109.{u}` as a set (`R_109_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_109_units_eq :
    (units R_109.{u} : Set (R_109.{u})) =
      {f : R_109.{u} | ∃ (m : ℤ) (a : CozzensField.{u}), a ≠ 0 ∧ f = SkewMonoidAlgebra.single
        (Multiplicative.ofAdd m) a} :=
  Set.ext fun y => R_109_mem_units_iff (f := y)

end DartLean
