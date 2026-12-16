module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_125.Def

@[expose] public section

/-! # `RINGRELATION_000659`: the first Weyl algebra embeds in the second -/

namespace DartLean

@[dart_ring_rel]
theorem RR_659 : SubringOf R_66 R_125 :=
  ⟨R_125.ι, R_125.ι_injective⟩

end DartLean
