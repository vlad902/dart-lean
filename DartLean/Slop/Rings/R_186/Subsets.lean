module

public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Rings.R_186.P_26
public import DartLean.Slop.Socle.SocleReduced

@[expose] public section

open MvPolynomial

namespace DartLean

/-- An element of `R_186` is a unit iff its image in `A = ℚ[a,b,c]/(a²-a+bc)` is a unit (the
kernel of `R_186 ↠ A` is the Jacobson radical). -/
theorem R_186_mem_units_iff (x : R_186) : x ∈ units R_186 ↔ IsUnit (R_186.Core.toA x) :=
  isUnit_iff_isUnit_map_of_ker_le_jacobson R_186.Core.toA R_186.Core.toA_surjective fun y hy => by
    rw [DartLean.R_186_jacobson_eq]; exact hy

/-- `units R_186` as a set (`R_186_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_186_units_eq :
    (units R_186 : Set R_186) = {x : R_186 | IsUnit (R_186.Core.toA x)} :=
  Set.ext fun y => R_186_mem_units_iff (x := y)

end DartLean
