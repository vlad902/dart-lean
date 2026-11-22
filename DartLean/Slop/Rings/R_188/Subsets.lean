module

public import DartLean.Slop.Rings.R_188.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_188.Properties

@[expose] public section

namespace DartLean

/-- `R_188` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_188_zeroDivisors_eq (prm : R_188.Param) : zeroDivisors (R_188 prm) = (units (R_188 prm))ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr (P_14_R_188 prm)

end DartLean
