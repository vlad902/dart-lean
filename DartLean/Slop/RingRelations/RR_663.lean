module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_226.Def

@[expose] public section

/-! # Real-analytic germs embed into smooth germs -/

namespace DartLean

@[dart_ring_rel]
theorem RR_663 : SubringOf R_226 R_155 := ⟨R_226.toSmooth, R_226.toSmooth_injective⟩

end DartLean
