module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_231.Def
public import DartLean.Slop.Rings.R_177.Def

@[expose] public section

/-! # Eventually periodic rational sequences are a subring of the full product -/

namespace DartLean

@[dart_ring_rel]
theorem RR_677 : SubringOf R_231 R_177 := ⟨(EvPeriodic ⊤).subtype, Subtype.val_injective⟩

end DartLean
