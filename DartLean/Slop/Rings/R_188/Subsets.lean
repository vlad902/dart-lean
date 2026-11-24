module

public import DartLean.Slop.Rings.R_188.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_188.Properties
public import DartLean.Slop.Rings.R_188.Units

@[expose] public section

namespace DartLean

/-- `R_188` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_188_zeroDivisors_eq (prm : R_188.Param) : zeroDivisors (R_188 prm) = (units (R_188 prm))ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr (P_14_R_188 prm)

/-- **Units of `ℚG`**: `x` is a unit iff its support lies in a finite subgroup `H` of the locally
finite group `G` and the determinant of left multiplication by `x` on `ℚ[H]` (entries `x(g h⁻¹)`)
is nonzero. -/
@[dart_ring_fact]
theorem R_188_units_eq (prm : R_188.Param) :
    units (R_188 prm) =
      {x | ∃ (H : Subgroup (R_188.G prm)) (hH : Finite H),
        R_188.stageContains prm H x ∧ R_188.stageDet prm H hH x ≠ 0} :=
  Set.ext fun x => R_188.isUnit_iff prm x

end DartLean
