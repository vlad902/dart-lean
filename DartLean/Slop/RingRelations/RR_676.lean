module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_227.Def
public import DartLean.Slop.Rings.R_231.Def

@[expose] public section

/-! # The periodic tail of an eventually periodic rational sequence -/

namespace DartLean

@[dart_ring_rel]
theorem RR_676 : ImageOf R_227 R_231 := ⟨EvPeriodic.tail ⊤, EvPeriodic.tail_surjective⟩

end DartLean
