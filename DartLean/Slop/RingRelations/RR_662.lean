module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_225.Def

@[expose] public section

/-! # Smooth germs embed into continuous germs -/

namespace DartLean

@[dart_ring_rel]
theorem RR_662 : SubringOf R_155 R_225 := ⟨R_225.ofSmooth, R_225.ofSmooth_injective⟩

end DartLean
