module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_226.Def
public import DartLean.Slop.Rings.R_27.Def

@[expose] public section

/-! # Taylor expansion embeds real-analytic germs into formal power series -/

namespace DartLean

@[dart_ring_rel]
theorem RR_664 : SubringOf R_226 R_27 := ⟨R_226.taylor, R_226.taylor_injective⟩

end DartLean
