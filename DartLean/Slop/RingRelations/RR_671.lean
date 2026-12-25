module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_230.Def
public import DartLean.Slop.Rings.R_177.Def

@[expose] public section

/-! # The restricted product is a subring of the full product -/

namespace DartLean

@[dart_ring_rel]
theorem RR_671 : SubringOf R_230 R_177 := ⟨R_230.subring.subtype, Subtype.val_injective⟩

end DartLean
