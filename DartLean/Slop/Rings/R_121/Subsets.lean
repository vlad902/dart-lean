module

public import DartLean.Slop.Rings.R_121.Udim

@[expose] public section

namespace DartLean

universe u

/-- `nilpotents (R_121 prm)` as a set (`DartLean.R_121.mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_121_nilpotents_eq (prm : R_121.Param.{u}) :
    (nilpotents (R_121 prm) : Set (R_121 prm)) = {x : R_121 prm | x * x = 0} :=
  Set.ext fun y => DartLean.R_121.mem_nilpotents_iff (x := y)

end DartLean
