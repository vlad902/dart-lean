module

public import DartLean.Slop.Rings.R_1.P_114
public import DartLean.Rings.R_1.Properties
public import DartLean.Slop.RingTheorems.T_341

@[expose] public section

namespace DartLean

/-- `ℤ` is atomic (a UFD, `T_341`). -/
@[dart_ring_property]
theorem P_124_R_1 : P_124 R_1 := (T_341.mp ⟨P_1_R_1, P_114_R_1⟩).2.1

end DartLean
