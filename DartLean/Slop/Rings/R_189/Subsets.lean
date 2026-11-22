module

public import DartLean.Slop.Rings.R_189.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_189.P_14

@[expose] public section

namespace DartLean

/-- `R_189` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_189_zeroDivisors_eq : zeroDivisors R_189 = (units R_189)ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr R_189.P_14_R_189

end DartLean
